module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import TauCeti.Analysis.Fourier.Monomial
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Fourier inversion and volume truncation for alternating cycles -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary170

private noncomputable abbrev prob (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ≥0∞ :=
  ((A.val.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) / susceptibility L β

private theorem prob_eval {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) : volumeBiased L β F = ∑' A : Shape, prob L β A * F A.val := by
  classical
  unfold prob
  erw [tsum_subtype {A : Finset Site | A.Nonempty} (fun A => ((A.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β * F A)]
  rw [volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases ha : A.Nonempty
  · simp [ha, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv]; ac_rfl
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ha
    simp

private theorem phase_eNorm_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ j ∈ s, a j‖ₑ = ∏ j ∈ s, ‖a j‖ₑ := by
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

private theorem continuous_cycle_word {X : Type*} {m : ℕ} [NeZero m]
    {w : X → ℝ≥0∞} (hw : ∑' x, w x = 1)
    {H : UnitAddTorus (Fin 6) → Fin m → X → X → ℂ}
    (hc : ∀ j x y, Continuous fun θ => H θ j x y)
    (r : Fin m → X → ℝ≥0∞) (hr : ∀ j, (∑' x, w x * (r j x)^2) < ⊤)
    (hH : ∀ θ j x y, ‖H θ j x y‖ₑ ≤ r j x) :
    let f := fun θ (u : Fin m → X) => ∏ j, ((w (u j)).toReal : ℂ) * H θ j (u j) (u (j+1))
    (∀ θ, Summable (f θ)) ∧ Continuous (fun θ => ∑' u, f θ u) := by
  intro f
  let M := fun (u : Fin m → X) => ∏ j, w (u j) * r j (u j)
  have hM : (∑' u, M u) < ⊤ := cycle_majorant hw r hr
  have hw' (x) : w x ≠ ⊤ := (le_tsum w x).trans_lt (hw ▸ ENNReal.one_lt_top) |>.ne
  have bound (u : Fin m → X) (θ) : ‖f θ u‖ ≤ (M u).toReal := by
    rw [← toReal_eNorm]
    apply ENNReal.toReal_mono ((le_tsum M u).trans_lt hM).ne
    simp only [f, phase_eNorm_prod, eNorm_mul, Auxiliary93.enorm_real _ (hw' _), M]
    gcongr with i
    exact hH θ i _ _
  have hsum := ENNReal.summable_toReal hM.ne
  refine ⟨fun θ => hsum.of_norm_bounded fun u => bound u θ,
    continuous_tsum (fun u => ?_) hsum bound⟩
  exact continuous_finsetProd _ fun j _ => continuous_const.mul (hc j _ _)

private theorem continuous_block (v : Site → ℂ)
    (hs : Summable (fun z => mFourier z (0 : UnitAddTorus (Fin 6)) * v z)) :
    Continuous fun θ : UnitAddTorus (Fin 6) => ∑' z, mFourier z θ * v z := by
  have h : Summable v := by simpa [mFourier] using hs
  exact continuous_tsum (fun z => (mFourier z).continuous.mul continuous_const) h.norm
    (fun z θ => by simp)

private noncomputable abbrev term (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (b : ℕ)
    (t : ℕ → ℝ≥0) (A C : Shape) (z : Site) : ℂ :=
  mFourier z θ * markedContactKernel L β (fun η E x y =>
    finLift (fun B => (normalizedVolume L β B : ℂ)^b) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
private noncomputable abbrev word {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Fin m → Shape) : ℂ :=
  ∏ j, ((prob L β (A j)).toReal : ℂ) * (((normalizedVolume L β (A j).val : ℂ)^a j) *
    ∑' z, term L β θ (b j) (t j) (A j) (A (j+1)) z)
private noncomputable abbrev kernel (L : ℕ) (β : ℝ≥0) (a b : ℕ) (t : ℕ → ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (A C : Shape) :=
  (normalizedVolume L β A.val : ℂ)^a * ∑' z, term L β θ b t A C z
private noncomputable abbrev energy (L : ℕ) (β : ℝ≥0) (H : Shape → Shape → ℂ) :=
  ∑' A, ∑' C, prob L β A * prob L β C * ‖H A C‖ₑ^2
private noncomputable def q (L : ℕ) (β : ℝ≥0) (a b : ℕ) (t : ℕ → ℝ≥0) (A C : Shape) (z : Site) :=
  (if 0 ∈ A.val then Auxiliary93.shapeProb L β ∅ A.val * volumeMark L β a A.val *
    Kpos L β b t A.val (z +ᵥ C.val) else 0) / C.val.card / ENNReal.ofReal ((flowG L β * chiReal L β)^2)
private theorem q_word {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (A : Fin m → Shape) (d : Fin m → Site) :
    (∏ j, q L β (a j) (b j) (t j) (A j) (A (j+1)) (d j)) * ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) =
      ∏ j, rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β (a j) (A j).val *
          Kpos L β (b j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)) := by
  classical
  let V j := Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β (a j) (A j).val *
    Kpos L β (b j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)
  let k := ENNReal.ofReal ((flowG L β * chiReal L β)^2)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos (Auxiliary243.flowG_pos hL hb)
    (chiReal_pos (by simpa using hb))))).ne'
  have hroot j : rootWeight (A j) 0 * V j = (if 0 ∈ (A j).val then V j else 0) / (A j).val.card := by
    split_ifs with h <;> simp [rootWeight, h, div_eq_mul_inv, mul_comm]
  change _ = ∏ j, rootWeight (A j) 0 * V j
  rw [pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]
  simp only [hroot, q, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show (∏ j, ((A (j+1)).val.card : ℝ≥0∞)⁻¹) = ∏ j, ((A j).val.card : ℝ≥0∞)⁻¹ from
    Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun j => ((A j).val.card : ℝ≥0∞)⁻¹)]
  change (_ * _) * k⁻¹ ^ m * k ^ m = _
  rw [mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_pow, mul_one]

private theorem q_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) (z : Site) : q L β a b t A C z ≠ ⊤ := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  apply ENNReal.div_ne_top _ (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hG hχ))).ne'
  apply ENNReal.div_ne_top _ (by exact_mod_cast C.property.card_pos.ne')
  split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      (Kpos_finite hL hb b t ht _ _).ne
  · exact ENNReal.zero_ne_top

private theorem coeff_term {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (a b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) (z : Site) :
    ((q L β a b t A C z).toReal : ℂ) * mFourier z θ = ((prob L β A).toReal : ℂ) *
      (normalizedVolume L β A : ℂ)^a * term L β θ b t A C z := by
  have hz : 0 ≤ normalizedVolume L β A.val :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [term, Kpos_kernel hL hb b t ht, q, prob, Auxiliary93.rootProb_eq, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)]
  split_ifs <;> simp only [ENNReal.toReal_mul, volumeMark, ENNReal.toReal_ofReal (pow_nonneg hz _),
    ENNReal.toReal_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  rw [← chiReal_coe L β]
  push_cast
  have hcA : (A.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.property.card_ne_zero
  have hcC : (C.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.property.card_ne_zero
  have hG : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast (Auxiliary243.flowG_pos hL hb).ne'
  have hχ : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).ne'
  field_simp

private theorem raw_fourier {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j n, t j n ≤ 1) (hs : ∀ j A C, Summable (term L β 0 (b j) (t j) A C))
    (hw : Summable (word L β a b t 0)) :
    let R := raw L β (fun _ => 0) (fun i => volumeMark L β (degrees a b i)) t
    R < ⊤ ∧ (R.toReal : ℂ) =
      (((flowG L β * chiReal L β)^(2*m) : ℝ) : ℂ) * ∫ θ, ∑' A, word L β a b t θ A := by
  classical
  intro R
  let c (A : Fin m → Shape) (j : Fin m) (z : Site) := (q L β (a j) (b j) (t j) (A j) (A (j+1)) z).toNNReal
  have hc θ A j z : (c A j z : ℂ) * mFourier z θ =
      ((prob L β (A j)).toReal : ℂ) * (normalizedVolume L β (A j).val : ℂ)^a j *
        term L β θ (b j) (t j) (A j) (A (j+1)) z := coeff_term hL hb θ _ _ _ (ht j) _ _ _
  have hs' A j : Summable (c A j) := by
    have h := (hs j (A j) (A (j+1))).mul_left
      (((prob L β (A j)).toReal : ℂ) * (normalizedVolume L β (A j).val : ℂ)^a j)
    simp_rw [← hc 0 A j] at h
    exact NNReal.summable_coe.mp (Complex.summable_ofReal.mp (by simpa [mFourier] using h))
  have hword θ A : (∏ j, ∑' z, (c A j z : ℂ) * mFourier z θ) = word L β a b t θ A := by
    simp only [hc, tsum_mul_left, word, mul_assoc]
  have hzero A : ((∏ j, ∑' z, c A j z : ℝ≥0) : ℂ) = word L β a b t 0 A := by
    simpa only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, mul_one, ← Complex.ofReal_tsum, NNReal.coe_tsum, Complex.ofReal_prod,
      NNReal.coe_prod] using hword 0 A
  have hs0 := NNReal.summable_coe.mp (Complex.summable_ofReal.mp (hw.congr fun A => (hzero A).symm))
  let S := ∑' p : (Fin m → Shape) × (Fin m → Site), if ∑ j, p.2 j = 0 then ∏ j, (c p.1 j (p.2 j) : ℝ≥0∞) else 0
  obtain ⟨hfin,hreal⟩ := closed_fourier c hs' hs0
  simp_rw [hword] at hreal
  have heq : R = S * ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) := by
    have hco A j z : (c A j z : ℝ≥0∞) = _ := ENNReal.coe_toNNReal (q_finite hL hb (a j) (b j) (t j) (ht j) (A j) (A (j+1)) z)
    dsimp only [R, S]
    rw [raw_volume_formula, tsum_prod']
    simp only [← ENNReal.tsum_mul_right, hco, ite_mul, zero_mul, q_word hL hb]
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg
    (Auxiliary243.flowG_pos hL hb).le (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).le) _),
    Complex.ofReal_mul, hreal]
  exact ⟨ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top, mul_comm ..⟩

private noncomputable abbrev volumeMass {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) := raw L β (fun _ => 0) (fun i => volumeMark L β (degrees a b i)) t /
      ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))

private theorem fixed_trace {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1)
    (hs : ∀ j A C, Summable (term L β 0 (b j) (t j) A C)) (hw : Summable (word L β a b t 0)) :
    volumeMass L β a b t < ⊤ ∧ alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n) =
      (volumeMass L β a b t).toReal ∧ ((volumeMass L β a b t).toReal : ℂ) =
      (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ) := by
  obtain ⟨hχ, hlam, hξ, hid⟩ := Auxiliary269.stopped_facts hL hb hβ
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hU : 0 < cycleUnitU L β (2*m) := by unfold cycleUnitU; positivity
  have hden (a : Fin (2*m) → ℕ) : 0 < exposureUnit L β (ContactGraph.cycle m) a := by
    change 0 < cycleUnitU L β (2*m) * zetaReal L β ^ _
    positivity
  obtain ⟨hr, hf⟩ := raw_fourier hL hb a b t ht hs hw
  refine ⟨ENNReal.div_lt_top hr.ne (ENNReal.ofReal_pos.mpr (hden _)).ne', ?_, ?_⟩
  · erw [ordinary_raw, volumeMass, ENNReal.toReal_div, ENNReal.toReal_ofReal (hden _).le,
      raw_normalized, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hζ.le) _)]
    simp only [exposureUnit, ContactGraph.cycle, ite_true, Finset.sum_const_zero, Nat.cast_zero,
      zero_sub, zpow_sub₀ hζ.ne', zpow_natCast, zpow_neg, inv_pow]
    field_simp
    rfl
  · erw [volumeMass, ENNReal.toReal_div, ENNReal.toReal_ofReal (hden _).le, Complex.ofReal_div, hf,
      nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hξ.le _), Complex.real_smul]
    simp only [exposureUnit, ContactGraph.cycle, ite_true, cycleUnitU, hid, Finset.sum_const_zero, Nat.cast_zero, zero_sub, zpow_neg, zpow_ofNat, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv]
    have hC : 0 < continuumC4 := by unfold continuumC4; positivity
    field_simp (disch := norm_cast; positivity)
private noncomputable abbrev halfPow (x : ℝ≥0∞) := x ^ (1/2 : ℝ)
private theorem halfSq (x : ℝ≥0∞) : halfPow x ^ 2 = x := by
  rw [halfPow, ← ENNReal.rpow_mul_natCast]; norm_num

private theorem schwarz {X : Type*} (f g : X → ℝ≥0∞) :
    (∑' x, f x * g x) ≤ halfPow (∑' x, f x ^ 2) * halfPow (∑' x, g x ^ 2) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq s f g Real.HolderConjugate.two_two
  simp only [ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num))
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)))

private noncomputable abbrev hsNorm {X : Type*} (K : X → X → ℝ≥0∞) :=
  halfPow (∑' x, ∑' y, K x y ^ 2)

private theorem hs_composition {X : Type*} (K J : X → X → ℝ≥0∞) :
    hsNorm (fun x z => ∑' y, K x y * J y z) ≤ hsNorm K * hsNorm J := by
  unfold hsNorm halfPow
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  calc
    _ ≤ ∑' x, ∑' z, (∑' y, K x y ^ 2) * (∑' y, J y z ^ 2) := by
      refine tsum_le_tsum fun x => tsum_le_tsum fun z => ?_
      exact (pow_le_pow_left' (schwarz (K x) (fun y => J y z)) 2).trans_eq (by rw [mul_pow, halfSq, halfSq])
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, tsum_comm (f := fun z y => J y z ^ 2), ENNReal.tsum_mul_right]

private theorem word_snoc {X : Type*} {n : ℕ} (K : Fin (n+2) → X → X → ℝ≥0∞)
    (A : Fin (n+1) → X) (x : X) :
    (∏ j, K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      (∏ j : Fin n, K j.castSucc.castSucc (A j.castSucc) (A j.succ)) *
        K (Fin.last n).castSucc (A (Fin.last n)) x * K (Fin.last (n+1)) x (A 0) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [cast_next, Fin.snoc_castSucc, Fin.snoc_last, Fin.last_add_one, Fin.succ_last,
    ← Fin.castSucc_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc]

private theorem cycle_hs {X : Type*} (n : ℕ) (K : Fin (n+2) → X → X → ℝ≥0∞) :
    (∑' A : Fin (n+2) → X, ∏ j, K j (A j) (A (j+1))) ≤ ∏ j, hsNorm (K j) := by
  induction n with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 2 => X)).tsum_eq, tsum_prod', Fin.prod_univ_two]
    simp_rw [Fin.snocEquiv_apply, word_snoc, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    let e := Equiv.funUnique (Fin 1) X
    simp_rw [← e.symm.tsum_eq]
    change (∑' x, ∑' y, K 0 y x * K 1 x y) ≤ _
    have h := schwarz (fun p : X × X => K 0 p.2 p.1) (fun p => K 1 p.1 p.2)
    simpa only [tsum_prod', tsum_comm (f := fun x y => K 0 y x ^ 2), hsNorm] using h
  | succ n ih =>
    let p := Fin.last (n+1)
    let q := Fin.last (n+2)
    let J := Fin.snoc (α := fun _ => X → X → ℝ≥0∞) (fun i : Fin (n+1) => K i.castSucc.castSucc)
      (fun x z => ∑' y, K p.castSucc x y * K q y z)
    have hEq : (∑' A : Fin (n+3) → X, ∏ j, K j (A j) (A (j+1))) = ∑' A : Fin (n+2) → X, ∏ j, J j (A j) (A (j+1)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (n+3) => X)).tsum_eq, tsum_prod', tsum_comm]
      refine tsum_congr fun A => ?_
      simp only [Fin.snocEquiv_apply, word_snoc, mul_assoc, ENNReal.tsum_mul_left]
      rw [Fin.prod_univ_castSucc (f := fun j => J j (A j) (A (j+1)))]
      simp only [J, Fin.snoc_castSucc, Fin.snoc_last, cast_next, Fin.last_add_one, p, q]
    rw [hEq]
    refine (ih J).trans ?_
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun j => hsNorm (K j)),
      Fin.prod_univ_castSucc (f := fun j => hsNorm (K j.castSucc)), mul_assoc]
    simp only [J, Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_le_mul_right (hs_composition (K p.castSucc) (K q)) _

private theorem trace_le_hs {m : ℕ} [NeZero m] (hm : 2 ≤ m) (L : ℕ) {β : ℝ≥0}
    (H : Fin m → Shape → Shape → ℂ) :
    ‖∑' A : Fin m → Shape, ∏ j, ((prob L β (A j)).toReal : ℂ) * H j (A j) (A (j+1))‖ₑ ≤
      ∏ j, halfPow (energy L β (H j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  let p := prob L β
  let K := fun j x y => halfPow (p x) * halfPow (p y) * ‖H j x y‖ₑ
  have hp A : prob L β A ≠ ⊤ := ENNReal.div_ne_top (by finiteness)
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum fun A => le_of_eq ?_).trans ((cycle_hs n K).trans_eq ?_))
  · simp only [phase_eNorm_prod, eNorm_mul, Auxiliary93.enorm_real _ (hp _), Finset.prod_mul_distrib, K]
    rw [show (∏ j, halfPow (p (A (j+1)))) = ∏ j, halfPow (p (A j)) from
      Equiv.prod_comp (Equiv.addRight (1 : Fin (n+2))) (fun j => halfPow (p (A j)))]
    rw [← sq, ← Finset.prod_pow]
    simp only [halfSq, p]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [K, hsNorm, energy, mul_pow, halfSq, p]
private noncomputable abbrev bareEnergy (L : ℕ) (β : ℝ≥0) (k : UnitAddTorus (Fin 6)) :=
  volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun C =>
    ‖(∑' z : Site, mFourier z k * markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (·+z))) /
        ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
private theorem ordinary_energy {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) :
    energy L β (kernel L β 0 0 (fun _ => 1) k) = bareEnergy L β k := by
  have hK (A C : Finset Site) : markedContactKernel L β
      (fun _ E _ _ => finLift (fun _ => (1 : ℂ)) E) A C = markedContactKernel L β (fun _ _ _ _ => 1) A C := by
    unfold markedContactKernel
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    refine tsum_congr fun E => ?_
    have hf : (E : Set Site).Finite := by
      obtain ⟨E, x, _, rfl⟩ := E
      exact (hω x).subset fun _ hy => isUpperSet_connection _ _ (show closeAt (A ∪ C) ω ≤ ω by intro e; cases he : ω e <;> simp [closeAt, he]) hy
    simp [finLift, hf]
  simp only [energy, bareEnergy, prob_eval hb, finLift_coe, kernel, term, pow_zero, one_mul,
    NNReal.coe_one, Complex.ofReal_one, mul_one, hK, image_eq_vadd, tsum_div_const, mul_assoc,
    ← ENNReal.tsum_mul_left]

private theorem two_ordinary_bound {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (i j : Fin m) (hij : i ≠ j) (hi : a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1)
    (hj : a j = 0 ∧ b j = 0 ∧ ∀ n, t j n = 1) (B : ℝ≥0∞) (hfin : B ≠ ⊤)
    (hB : ∀ θ k, energy L β (kernel L β (a k) (b k) (t k) θ) ≤ B) :
    (∫⁻ θ, ‖∑' A, word L β a b t θ A‖ₑ ∂nuMeasure L β) ≤
      halfPow B ^ (m-2) * ∫⁻ θ, bareEnergy L β θ ∂nuMeasure L β := by
  classical
  have hm : 1 < Fintype.card (Fin m) := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,j,hij⟩⟩
  rw [Fintype.card_fin] at hm
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hfin))]
  refine lintegral_mono fun θ => ?_
  let f := fun k => halfPow (energy L β (kernel L β (a k) (b k) (t k) θ))
  refine (trace_le_hs hm L (β := β) (fun k => kernel L β (a k) (b k) (t k) θ)).trans ?_
  change (∏ k, f k) ≤ _
  have hord k (h : a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1) : f k = halfPow (bareEnergy L β θ) := by
    simp only [f, h.1, h.2.1, funext h.2.2, ordinary_energy hb]
  have hjm : j ∈ (Finset.univ : Finset (Fin m)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i), ← Finset.prod_erase_mul _ f hjm,
    hord _ hi, hord _ hj, mul_assoc, ← sq, halfSq]
  apply mul_le_mul_left
  calc
    _ ≤ ∏ _k ∈ (Finset.univ.erase i).erase j, halfPow B := Finset.prod_le_prod (fun k _ =>
      ENNReal.rpow_le_rpow (hB θ k) (by norm_num))
    _ = _ := by simp [halfPow, Finset.card_erase_of_mem hjm, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.sub_sub]

private noncomputable abbrev rankExponent (m : ℕ) : ℝ := 4 + 3 / 2 * ((m-2 : ℕ) : ℝ)

private theorem scale_power (m : ℕ) {G x c U V : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hG : c * x ^ (0.287 : ℝ) ≤ G) (hU : 0 < U) (hV : 0 < V) :
    ((U * G ^ (-(3 : ℤ))) ^ (1/2 : ℝ)) ^ (m-2) * (V/G^4) / continuumC4 ≤
      (U ^ (1/2 : ℝ)) ^ (m-2) * V / continuumC4 * c ^ (-rankExponent m) *
        x ^ (-(0.287 * rankExponent m)) := by
  have hG' : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hx _)).trans_le hG
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have he : 0 ≤ rankExponent m := by unfold rankExponent; positivity
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.rpow_pos_of_pos hx _)) hG (neg_nonpos.mpr he)
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le] at h
  rw [show (0.287 : ℝ) * -rankExponent m = -(0.287 * rankExponent m) by ring] at h
  rw [← Real.rpow_intCast, show ((-(3 : ℤ) : ℤ) : ℝ) = -3 by norm_num,
    Real.mul_rpow hU.le (Real.rpow_nonneg hG'.le _), mul_pow, ← Real.rpow_mul hG'.le,
    ← Real.rpow_mul_natCast hG'.le, div_eq_mul_inv V, show (G^4)⁻¹ = G^(-(4:ℝ)) by rw [Real.rpow_neg hG'.le]; norm_num,
    ← mul_assoc, mul_right_comm _ (G ^ _) V, mul_assoc _ (G ^ _) (G ^ _), ← Real.rpow_add hG']
  have hex : (-3 : ℝ) * (1 / 2) * ((m - 2 : ℕ) : ℝ) + -4 = -rankExponent m := by unfold rankExponent; ring
  rw [hex]
  calc
    _ = ((U ^ (1/2 : ℝ))^(m-2) * V / continuumC4) * G ^ (-rankExponent m) := by ring
    _ ≤ _ := by simpa only [mul_assoc, pow_one] using mul_le_mul_of_nonneg_left h
                  (show 0 ≤ (U ^ (1/2 : ℝ))^(m-2) * V / continuumC4 by positivity)

private theorem mass_power {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (i j : Fin m) (hij : i ≠ j)
    (hi : a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1) (hj : a j = 0 ∧ b j = 0 ∧ ∀ n, t j n = 1)
    {U V c : ℝ} (hU : 0 < U) (hV : 0 < V) (hc : 0 < c) (hx : 0 < flowLambda L β)
    (hG : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hord : (∫⁻ θ, bareEnergy L β θ ∂nuMeasure L β) ≤ ENNReal.ofReal (V/flowG L β ^ 4))
    (hB : ∀ θ k, energy L β (kernel L β (a k) (b k) (t k) θ) ≤ ENNReal.ofReal (U * flowG L β ^ (-(3 : ℤ))))
    (hf : volumeMass L β a b t < ⊤)
    (hid : ((volumeMass L β a b t).toReal : ℂ) = (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ)) :
    volumeMass L β a b t ≤ ENNReal.ofReal (((U ^ (1/2 : ℝ)) ^ (m-2) * V / continuumC4 * c ^ (-rankExponent m)) *
      flowLambda L β ^ (-(0.287 * rankExponent m))) := by
  have hG' : 0 < flowG L β := (mul_pos hc (Real.rpow_pos_of_pos hx _)).trans_le hG
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hi' := two_ordinary_bound hb a b t i j hij hi hj _ ENNReal.ofReal_ne_top hB
  have h := (eNorm_integral_le_lintegral_eNorm _).trans (hi'.trans (mul_le_mul_right hord _))
  have hc4 : ‖(continuumC4 : ℂ)‖ₑ = ENNReal.ofReal continuumC4 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h4.le]
  rw [← Auxiliary93.enorm_real _ hf.ne, hid, div_eq_mul_inv, eNorm_mul, eNorm_inv (by exact_mod_cast h4.ne'), hc4]
  apply (mul_le_mul_left h _).trans
  rw [halfPow, ENNReal.ofReal_rpow_of_pos (mul_pos hU (zpow_pos hG' _)), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos h4]
  exact ENNReal.ofReal_le_ofReal (scale_power m hc hx hG hU hV)

private noncomputable abbrev massOf {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :=
  raw L β (fun _ => 0) f t / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
private theorem reconstruct {m : ℕ} (d : Fin (2*m) → ℕ) :
    degrees (d ∘ even) (d ∘ odd) = d := by
  funext i
  simp only [degrees, ContactGraph.cycle, beq_iff_eq, Function.comp_apply]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp [even, odd, half] <;> omega

private def bump {m : ℕ} (d : Fin (2*m) → ℕ) (Q : ℕ) (i j : Fin (2*m)) :=
  d j + if j = i ∧ d j ≠ 0 then Q else 0

private theorem atom_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (d : ι → ℕ) (Q : ℕ) {x ν : ℝ} (hx : 0 < x) :
    (∏ i, ENNReal.ofReal (z i ^ d i)) ≤
      (∏ i, if d i = 0 ∨ z i ≤ x ^ (-ν) then ENNReal.ofReal (z i ^ d i) else 0) +
      ENNReal.ofReal (x ^ (ν * Q)) * ∑ i, ∏ j, ENNReal.ofReal (z j ^ (d j +
        if j = i ∧ d j ≠ 0 then Q else 0)) := by
  classical
  by_cases h : ∀ i, d i = 0 ∨ z i ≤ x ^ (-ν)
  · simp [h]
  push Not at h
  obtain ⟨i,hd,hgt⟩ := h
  have he j : ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0)) =
      ENNReal.ofReal (z j ^ d j) * (if j = i then ENNReal.ofReal (z j ^ Q) else 1) := by
    by_cases hj : j = i <;> simp [hj, hd, pow_add, ENNReal.ofReal_mul (pow_nonneg (hz _) _)]
  have hcost : 1 ≤ x ^ (ν * Q) * z i ^ Q := by
    rw [Real.rpow_mul_natCast hx.le, ← mul_pow]
    apply one_le_pow₀
    rw [← inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hx _), ← Real.rpow_neg hx.le]
    exact hgt.le
  apply le_add_left
  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun i => ∏ j,
    ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0))) (fun _ _ => zero_le) (Finset.mem_univ i)) _)
  simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  exact le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hcost)

private noncomputable abbrev cutMark {m : ℕ} (L : ℕ) (β : ℝ≥0) (ν : ℝ)
    (d : Fin (2*m) → ℕ) (i : Fin (2*m)) (A : Finset Site) :=
  if d i = 0 ∨ normalizedVolume L β A ≤ flowLambda L β ^ (-ν) then volumeMark L β (d i) A else 0
private theorem mass_tail {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (hx : 0 < flowLambda L β)
    (d : Fin (2*m) → ℕ) (ν : ℝ) (Q : ℕ) (t : Fin m → ℕ → ℝ≥0) :
    massOf L β (fun i => volumeMark L β (d i)) t - massOf L β (cutMark L β ν d) t ≤
      ENNReal.ofReal (flowLambda L β ^ (ν * Q)) * ∑ i, massOf L β (fun j => volumeMark L β (bump d Q i j)) t := by
  classical
  let w (A : Tuple m) := atomWeight L β t A / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let F (f : Fin (2*m) → Finset Site → ℝ≥0∞) (A : Tuple m) := w A * ∏ i, f i (A i)
  have hF f : massOf L β f t = ∑' A, F f A := by
    simp only [massOf, raw_atomic, pow_zero, one_mul, div_eq_mul_inv, ← ENNReal.tsum_mul_right, F, w]
    exact tsum_congr fun A => mul_right_comm .. 
  let U := fun i => volumeMark L β (d i)
  let C := cutMark L β ν d
  let V := fun i j => volumeMark L β (bump d Q i j)
  let c := ENNReal.ofReal (flowLambda L β ^ (ν * Q))
  have hpoint (A : Tuple m) : F U A ≤ F C A + c * ∑ i, F (V i) A := by
    dsimp only [F]
    rw [← Finset.mul_sum, mul_left_comm c, ← mul_add]
    apply mul_le_mul_right
    let z (i : Fin (2*m)) := normalizedVolume L β (A i)
    have hz (i) : 0 ≤ z i := div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simpa only [U, C, V, c, cutMark, volumeMark, bump, z] using atom_tail z hz d Q (ν := ν) hx
  apply tsub_le_iff_left.mpr
  change massOf L β U t ≤ massOf L β C t + c * ∑ i, massOf L β (V i) t
  simpa only [hF, tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] using tsum_le_tsum hpoint

private structure Estimates {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (C : ℝ) : Prop where
  series : ∀ θ j A B, Summable (term L β θ (b j) (t j) A B)
  words : ∀ θ, Summable (word L β a b t θ)
  integrable : Integrable (fun θ => ∑' A, word L β a b t θ A) (nuMeasure L β)
  finite : volumeMass L β a b t < ⊤
  trace : (alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n) : ℂ) =
    (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ)
  bound : ∀ i j, i ≠ j → (a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1) →
    (a j = 0 ∧ b j = 0 ∧ ∀ n, t j n = 1) → volumeMass L β a b t ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-(0.287 * rankExponent m)))

end Z6.Auxiliary170

namespace Z6
open Auxiliary170

end Z6

end
