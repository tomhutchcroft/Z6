module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion

/-! # Fourier energy and high trace powers -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion
private theorem fourier_energy_mono {L : ℕ} {β : ℝ≥0}
    (f g : Site → ℝ≥0∞) (hg : ∑' z, g z ≠ ⊤) (hfg : ∀ z, f z ≤ g z) :
    let transform := fun (c : Site → ℝ≥0∞) (θ : UnitAddTorus (Fin 6)) =>
      ∑' z : Site, ((c z).toReal : ℂ) • mFourier z θ
    (∫⁻ θ, ‖transform f θ‖ₑ ^ 2 ∂nuMeasure L β) ≤
      ∫⁻ θ, ‖transform g θ‖ₑ ^ 2 ∂nuMeasure L β := by
  intro transform
  have hfin (c : Site → ℝ≥0∞) (hc : ∑' z : Site, c z ≠ ⊤) (z) : c z ≠ ⊤ :=
    ne_top_of_le_ne_top hc (le_tsum _ z)
  have hs (c : Site → ℝ≥0∞) (hc : ∑' z : Site, c z ≠ ⊤) :
      Summable fun z => ‖((c z).toReal : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.summable_toReal hc
  have hf := ne_top_of_le_ne_top hg (tsum_le_tsum hfg)
  simp only [nuMeasure, lintegral_smul_measure]
  apply mul_le_mul_right
  refine (Auxiliary214.hy_forward _ (hs f hf)).trans ((tsum_le_tsum fun z => ?_).trans (Auxiliary214.hy_dual _ (hs g hg)))
  rw [Auxiliary93.enorm_real _ (hfin f hf z), Auxiliary93.enorm_real _ (hfin g hg z)]
  exact pow_le_pow_left' (hfg z) _

private theorem stopped_phi_energy {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hLam : 0 < flowLambda L β) {C : ℝ}
    (hC : let square := ∑' (x : Site) (y : Site) (z : Site),
        twoPoint L β x * twoPoint L β (y-x) * twoPoint L β (z-y) * twoPoint L β (-z)
      flowV L β ^ 2 * square.toReal / chiReal L β / flowLambda L β ≤ C) :
    (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal (continuumC4 * C) := by
  have hcont := Auxiliary214.continuous_phi hβ |>.pow 4
  have hint : Integrable (fun θ => phi L β θ ^ 4) (nuMeasure L β) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  have he := square_diagram_normalization hL hβ0 hβ
  simp only at hC
  rw [he, show (flowLambda L β / continuumC4 * (∫ θ, phi L β θ ^ 4 ∂nuMeasure L β)) /
      flowLambda L β = (∫ θ, phi L β θ ^ 4 ∂nuMeasure L β) / continuumC4 by field_simp] at hC
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hc).mp hC |>.trans_eq (mul_comm _ _))

private theorem attach_fourier_neg {L : ℕ} (hL : 1 ≤ L) (B : Finset Site)
    (θ : UnitAddTorus (Fin 6)) :
    ‖∑' w : Site, (attachWeight L B w : ℂ) * mFourier (-w) θ‖ ≤
      ‖∑ b ∈ B, mFourier b θ‖ := by
  have hsum (b : Site) :
      Summable fun w : Site => (interaction L (w-b) : ℂ) * mFourier (-w) θ :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun w => norm_nonneg _) (fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L _)]
      exact mul_le_of_le_one_right (Bridge.interaction_nonneg L _) (Auxiliary23.norm_mFourier_apply_le θ _))
        (Auxiliary214.summable_J L b))
  have hrw b : (∑' w : Site, (interaction L (w-b) : ℂ) * mFourier (-w) θ) =
      (∑' w : Site, (interaction L w : ℂ) * mFourier w θ) * mFourier (-b) θ := by
    rw [← (Equiv.addRight b).tsum_eq, ← (Equiv.neg Site).tsum_eq
      (fun w => (interaction L w : ℂ) * mFourier w θ), ← tsum_mul_right]
    refine tsum_congr (fun w => ?_)
    simp only [Equiv.coe_addRight, Equiv.neg_apply, add_sub_cancel_right, neg_add, mFourier_add,
      Bridge.interaction_neg, ← mul_assoc]
  simp only [attachWeight, Complex.ofReal_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun b _ => hsum b)]
  simp only [hrw, ← Finset.mul_sum, norm_mul]
  have hn : ‖∑ b ∈ B, mFourier (-b) θ‖ = ‖∑ b ∈ B, mFourier b θ‖ := by
    simp only [mFourier_neg, ← map_sum, Complex.norm_conj]
  rw [hn]
  exact mul_le_of_le_one_left (norm_nonneg _) (Auxiliary214.norm_Jhat_le hL θ)

private noncomputable abbrev exteriorMajorant (L : ℕ) (β : ℝ≥0)
    (A B : Finset Site) (z : Site) :=
  ∑' w : Site, Auxiliary214.tw L β A w * attachWeight L B (w-z)

private theorem exteriorMajorant_facts {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    (∀ z, 0 ≤ exteriorMajorant L β A B z) ∧ Summable (exteriorMajorant L β A B) ∧
    ∀ θ : UnitAddTorus (Fin 6), ‖∑' z, (exteriorMajorant L β A B z : ℂ) • mFourier z θ‖ ≤
      ‖∑ a ∈ A, mFourier a θ‖ * ‖∑ b ∈ B, mFourier b θ‖ * (chiReal L β * |phi L β θ|) := by
  obtain ⟨h₁, h₂, h₃⟩ := Auxiliary214.tw_facts hL hb A
  have ha := Auxiliary257.attachWeight_nonneg L B
  have has := Auxiliary257.summable_attachWeight L B
  have hnon z : 0 ≤ exteriorMajorant L β A B z := tsum_nonneg fun w => mul_nonneg (h₁ w) (ha _)
  let f := fun w : Site => (Auxiliary214.tw L β A w : ℂ)
  let g := fun w : Site => (attachWeight L B w : ℂ)
  have zeroEq z : (exteriorMajorant L β A B z : ℂ) = ∑' w, f w * g (w-z) := by
    rw [Complex.ofReal_tsum]
    simp only [f, g, Complex.ofReal_mul]
  have hs θ := Auxiliary214.conv_transform f g (Auxiliary214.summable_norm_ofReal h₂ h₁)
    (Auxiliary214.summable_norm_ofReal has ha) θ
  refine ⟨hnon, Summable.of_norm ((hs 0).1.congr fun z => ?_), fun θ => ?_⟩
  · rw [← zeroEq, Complex.norm_real]
  · simp_rw [← zeroEq] at hs
    simp only [smul_eq_mul]
    rw [(hs θ).2, norm_mul]
    simpa only [mul_right_comm] using mul_le_mul (by simpa only [f, smul_eq_mul] using h₃ θ)
      (by simpa only [g] using attach_fourier_neg hL B θ) (norm_nonneg _) (by
        exact mul_nonneg (norm_nonneg _) (mul_nonneg (chiReal_pos (by simpa using hb)).le (abs_nonneg _)))

private theorem tw_as_row {L : ℕ} {β : ℝ≥0}
    (A : Finset Site) (x : Site) :
    Auxiliary214.tw L β A x = ∑' w, attachWeight L A w * (twoPoint L β (w-x)).toReal := by
  unfold Auxiliary214.tw
  have hs (a : Site) :
      Summable fun w => interaction L (w-a) * (twoPoint L β (w-x)).toReal := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg)
      (fun w => mul_le_of_le_one_right (Bridge.interaction_nonneg L _) ?_) (Auxiliary214.summable_J L a)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β _)).trans_eq ENNReal.toReal_one
  rw [← Summable.tsum_finsetSum (fun a _ => hs a)]
  simp only [attachWeight, Finset.sum_mul]

private theorem kernel_le_exteriorMajorant {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A B : Auxiliary170.Shape) (z : Site) :
    Auxiliary93.kernel L β A.val (z +ᵥ B.val) ≤ ENNReal.ofReal (exteriorMajorant L β A.val B.val z) := by
  have hB : (z +ᵥ B.val).Nonempty := by
    rw [← Auxiliary170.image_eq_vadd]
    exact B.property.image _
  have hf : Auxiliary93.kernel L β A.val (z +ᵥ B.val) ≠ ⊤ := by
    rw [← kpos_one hb]
    exact (Auxiliary170.Kpos_finite hL hb 0 (fun _ => 1) (fun _ => le_rfl) _ _).ne
  rw [← ENNReal.ofReal_toReal hf, Auxiliary93.kernel_real L β _ _ A.property hB]
  apply ENNReal.ofReal_le_ofReal
  let C := z +ᵥ B.val
  let K (x y : Site) := attachWeight L A.val x *
    (twoPointOff L β (A.val ∪ C) x y).toReal * attachWeight L C y
  have hn (x y : Site) : 0 ≤ K x y :=
    mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
      (Auxiliary257.attachWeight_nonneg ..)
  have hd : Summable fun y => Auxiliary214.tw L β A.val y * attachWeight L B.val (y-z) := by
    obtain ⟨hn, hs, _⟩ := Auxiliary214.tw_facts hL hb A.val
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hn y) (Auxiliary257.attachWeight_nonneg ..))
      (fun y => mul_le_mul_of_nonneg_left ?_ (hn y)) (hs.mul_right (∑' y, attachWeight L B.val y))
    exact (Auxiliary257.summable_attachWeight L B.val).le_tsum (y-z) (fun _ _ => Auxiliary257.attachWeight_nonneg ..)
  have htranslate (y : Site) : attachWeight L C y = attachWeight L B.val (y-z) := by
    dsimp only [C]
    rw [← Auxiliary170.image_eq_vadd]
    exact (congrArg _ (sub_add_cancel y z).symm).trans (Auxiliary276.attachWeight_image ..)
  have hdom x y : K x y ≤ (attachWeight L A.val x * (twoPoint L β (x-y)).toReal) * attachWeight L B.val (y-z) := by
    dsimp only [K]
    rw [htranslate, Auxiliary13.twoPoint_sub_comm L β x y]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Auxiliary77.off_le ..)
      (Auxiliary257.attachWeight_nonneg ..)) (Auxiliary257.attachWeight_nonneg ..)
  have hsum (y : Site) : Summable fun x => attachWeight L A.val x * (twoPoint L β (x-y)).toReal := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg) _
      (Auxiliary257.summable_attachWeight L A.val)
    intro x
    exact mul_le_of_le_one_right (Auxiliary257.attachWeight_nonneg ..)
      ((ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β _)).trans_eq ENNReal.toReal_one)
  have hK : Summable (Function.uncurry K) := by
    have hrow (y : Site) : Summable (fun x => K x y) := Summable.of_nonneg_of_le (hn · y)
      (hdom · y) ((hsum y).mul_right _)
    have hrows : Summable fun y => ∑' x, K x y := Summable.of_nonneg_of_le (fun y => tsum_nonneg (hn · y))
      (fun y => by rw [tw_as_row, ← tsum_mul_right]
                   exact (hrow y).tsum_le_tsum (hdom · y) ((hsum y).mul_right _)) hd
    exact (summable_prod_of_nonneg (fun p => hn p.2 p.1)).mpr ⟨hrow, hrows⟩ |>.prod_symm
  change (∑' x, ∑' y, K x y) ≤ _
  rw [← hK.tsum_comm]
  refine Summable.tsum_le_tsum (fun y => ?_) hK.prod_symm.prod hd
  change _ ≤ Auxiliary214.tw L β A.val y * attachWeight L B.val (y-z)
  rw [tw_as_row, ← tsum_mul_right]
  exact (hK.prod_symm.prod_factor y).tsum_le_tsum (hdom · y) ((hsum y).mul_right _)

private theorem shape_mark_square {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    ∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A * ‖fourierMark θ A.val‖ₑ ^ 2 =
      ENNReal.ofReal (phi L β θ) := by
  have hp : ∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A = 1 := by
    simpa only [mul_one, Auxiliary170.prob_eval hb] using Auxiliary265.volumeBiased_one hb
  have hfin : (∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A * ‖fourierMark θ A.val‖ₑ ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (show (∑' A, Auxiliary170.prob L β A) ≠ ⊤ by rw [hp]; exact ENNReal.one_ne_top) ?_
    refine tsum_le_tsum fun A => mul_le_of_le_one_right' ?_
    rw [← Auxiliary214.ofReal_norm_sq]
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ _))
  have hφ := fourier_mark_norm hb θ
  change volumeBiasedReal L β (fun A => ‖fourierMark θ A‖^2) = phi L β θ at hφ
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun _ => sq_nonneg _), Auxiliary170.prob_eval hb] at hφ
  simp only [Auxiliary214.ofReal_norm_sq] at hφ
  rw [← hφ, ENNReal.ofReal_toReal hfin]

private theorem normalized_exterior_energy {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {N : ℝ} (hN : 0 ≤ N)
    (c : Auxiliary170.Shape → Auxiliary170.Shape → Site → ℝ≥0∞)
    (hc : ∀ A B z, c A B z ≤ ENNReal.ofReal (N * exteriorMajorant L β A.val B.val z)) :
    let Block := fun θ (A B : Auxiliary170.Shape) =>
      (∑' z, ((c A B z).toReal : ℂ) • mFourier z θ) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * B.val.card : ℝ) : ℂ)
    (∫⁻ θ, ∑' A : Auxiliary170.Shape, ∑' B : Auxiliary170.Shape,
      Auxiliary170.prob L β A * Auxiliary170.prob L β B * ‖Block θ A B‖ₑ ^ 2 ∂nuMeasure L β) ≤
        ENNReal.ofReal ((N / flowG L β ^ 2)^2) * ∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β := by
  intro Block
  let D (A B : Auxiliary170.Shape) := flowG L β ^ 2 * chiReal L β * (A.val.card : ℝ) * B.val.card
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hd A B : 0 < D A B := by
    have hA := A.property.card_pos
    have hB := B.property.card_pos
    dsimp only [D]
    positivity
  let F (A B : Auxiliary170.Shape) (z : Site) := c A B z / ENNReal.ofReal (D A B)
  let M (A B : Auxiliary170.Shape) (z : Site) := ENNReal.ofReal (N * exteriorMajorant L β A.val B.val z / D A B)
  let Fhat (A B : Auxiliary170.Shape) (θ : UnitAddTorus (Fin 6)) := ∑' z, ((F A B z).toReal : ℂ) • mFourier z θ
  let Mhat (A B : Auxiliary170.Shape) (θ : UnitAddTorus (Fin 6)) := ∑' z, ((M A B z).toReal : ℂ) • mFourier z θ
  have hF θ A B : Fhat A B θ = Block θ A B := by
    simp only [Fhat, F, ENNReal.toReal_div, ENNReal.toReal_ofReal (hd A B).le, smul_eq_mul,
      Complex.ofReal_div, div_mul_eq_mul_div, tsum_div_const, Block, D]
  have hle A B z : F A B z ≤ M A B z := by
    dsimp only [F, M]
    rw [ENNReal.ofReal_div_of_pos (hd A B)]
    exact ENNReal.div_le_div_right (hc A B z) _
  have hMfn A B : ∑' z, M A B z ≠ ⊤ := by
    obtain ⟨hn, hs, _⟩ := exteriorMajorant_facts hL hb A.val B.val
    dsimp only [M]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => div_nonneg (mul_nonneg hN (hn z)) (hd A B).le)
      ((hs.mul_left N).div_const _)]
    exact ENNReal.ofReal_ne_top
  have hp A : Auxiliary170.prob L β A ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hmeas (c' : Auxiliary170.Shape → Auxiliary170.Shape → Site → ℝ≥0∞) A B :
      Measurable (fun θ : UnitAddTorus (Fin 6) => ‖∑' z, ((c' A B z).toReal : ℂ) • mFourier z θ‖ₑ ^ 2) :=
    ((Measurable.tsum fun z : Site =>
      (mFourier z).continuous.measurable.const_smul ((c' A B z).toReal : ℂ)).eNorm).pow_const 2
  have hcompare :
      (∫⁻ θ, ∑' A, ∑' B, Auxiliary170.prob L β A * Auxiliary170.prob L β B * ‖Fhat A B θ‖ₑ ^ 2 ∂nuMeasure L β) ≤
        ∫⁻ θ, ∑' A, ∑' B, Auxiliary170.prob L β A * Auxiliary170.prob L β B * ‖Mhat A B θ‖ₑ ^ 2 ∂nuMeasure L β := by
    rw [lintegral_tsum (fun A => (Measurable.tsum fun B => (hmeas F A B).const_mul _).aemeasurable),
      lintegral_tsum (fun A => (Measurable.tsum fun B => (hmeas M A B).const_mul _).aemeasurable)]
    refine tsum_le_tsum fun A => ?_
    rw [lintegral_tsum (fun B => ((hmeas F A B).const_mul _).aemeasurable),
      lintegral_tsum (fun B => ((hmeas M A B).const_mul _).aemeasurable)]
    refine tsum_le_tsum fun B => ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hp A) (hp B)),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hp A) (hp B))]
    exact mul_le_mul_right (fourier_energy_mono (F A B) (M A B) (hMfn A B) (hle A B)) _
  simp_rw [hF] at hcompare
  refine hcompare.trans ?_
  have hnorm θ A B :
      ‖Mhat A B θ‖ ≤ (N / flowG L β ^ 2) *
        ‖fourierMark θ A.val‖ * ‖fourierMark θ B.val‖ * |phi L β θ| := by
    obtain ⟨hn, _, hh⟩ := exteriorMajorant_facts hL hb A.val B.val
    have heq : Mhat A B θ = ((N / D A B : ℝ) : ℂ) * ∑' z, (exteriorMajorant L β A.val B.val z : ℂ) • mFourier z θ := by
      simp only [Mhat, M, smul_eq_mul]
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hN (hn z)) (hd A B).le)]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hN (hd A B).le)]
    refine (mul_le_mul_of_nonneg_left (hh θ) (div_nonneg hN (hd A B).le)).trans_eq ?_
    simp only [Auxiliary214.fourierMark_coe, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), D]
    have hA : (A.val.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.property.card_ne_zero
    have hB : (B.val.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.property.card_ne_zero
    field_simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  have hbnd A B : ‖Mhat A B θ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((N / flowG L β ^ 2)^2) * ‖fourierMark θ A.val‖ₑ ^ 2 *
        ‖fourierMark θ B.val‖ₑ ^ 2 * ENNReal.ofReal (phi L β θ ^ 2) := by
    simp only [← Auxiliary214.ofReal_norm_sq, ← sq_abs (phi L β θ)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_pow, ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hnorm θ A B) _)
  let p A := Auxiliary170.prob L β A * ‖fourierMark θ A.val‖ₑ ^ 2
  let C := ENNReal.ofReal ((N / flowG L β ^ 2)^2)
  let Φ := ENNReal.ofReal (phi L β θ ^ 2)
  calc
    _ ≤ ∑' A : Auxiliary170.Shape, ∑' B : Auxiliary170.Shape, C * p A * (p B * Φ) := by
      refine tsum_le_tsum fun A => tsum_le_tsum fun B => (mul_le_mul_right (hbnd A B) _).trans_eq ?_
      dsimp only [C, p, Φ]
      ac_rfl
    _ = C * (∑' A, p A) * ((∑' B, p B) * Φ) := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]
    _ = _ := by
      simp only [p, Φ, C, shape_mark_square hb θ]
      have hh : 0 ≤ phi L β θ := by
        have h' := fourier_mark_norm hb θ
        rw [← h']
        apply div_nonneg (integral_nonneg fun _ => by positivity) hχ.le
      rw [← ENNReal.ofReal_mul hh, mul_assoc, ← ENNReal.ofReal_mul hh]
      rw [show phi L β θ * (phi L β θ * phi L β θ ^ 2) = phi L β θ ^ 4 by ring]

private noncomputable abbrev uniformTrace {X : Type*} (m : ℕ) [NeZero m]
    (w : X → ℝ) (K : X → X → ℂ) :=
  ∑' A : Fin m → X, ∏ j, (w (A j) : ℂ) * K (A j) (A (j+1))

private theorem uniformTrace_double {X : Type*} {m : ℕ} [NeZero m]
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : Summable w)
    (K : X → X → ℂ) (R : ℝ) (hR : 0 ≤ R) (hK : ∀ x y, ‖K x y‖ ≤ R) :
    uniformTrace (2*m) w K = uniformTrace m w (kernelCompose w K K) := by
  let e := Auxiliary170.twoRows m X
  let F (A B : Fin m → X) := ∏ j,
    (w (A j) : ℂ) * K (A j) (B j) * ((w (B j) : ℂ) * K (B j) (A (j+1)))
  have hEq (U : Fin (2*m) → X) : (∏ j, (w (U j) : ℂ) * K (U j) (U (j+1))) = F (e U).1 (e U).2 := by
    rw [Auxiliary170.prod_pairs]
    rw [show (∏ j : Fin m, (w (U (Auxiliary170.even j)) : ℂ) * K (U (Auxiliary170.even j)) (U (Auxiliary170.even j + 1)) *
        ((w (U (Auxiliary170.odd j)) : ℂ) * K (U (Auxiliary170.odd j)) (U (Auxiliary170.odd j + 1)))) =
        ∏ j : Fin m, (w (U (Auxiliary170.even j)) : ℂ) * K (U (Auxiliary170.even j)) (U (Auxiliary170.odd j)) *
          ((w (U (Auxiliary170.odd j)) : ℂ) * K (U (Auxiliary170.odd j)) (U (Auxiliary170.even (j+1)))) by
      apply Finset.prod_congr rfl
      intro j _
      rw [← finRotate_apply, Auxiliary170.rotate_even, ← finRotate_apply, Auxiliary170.rotate_odd]]
    rfl
  have hs : Summable (fun P : (Fin m → X) × (Fin m → X) => F P.1 P.2) :=
    e.summable_iff.mp ((bounded_cycle_summable w hw₀ hw (fun _ => K) R (fun _ => hK)).of_norm.congr hEq)
  unfold uniformTrace
  simp_rw [hEq]
  rw [e.tsum_eq (fun P => F P.1 P.2), hs.tsum_prod' fun A => hs.prod_factor A]
  refine tsum_congr fun A => ?_
  let G j b := (w (A j) : ℂ) * K (A j) b * ((w b : ℂ) * K b (A (j+1)))
  have hG j : Summable (G j) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun b => norm_nonneg _) (fun b => ?_)
      (hw.mul_right (w (A j) * R ^ 2))
    simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ _)]
    calc
      _ = (w (A j) * w b) * (‖K (A j) b‖ * ‖K b (A (j + 1))‖) := by ring
      _ ≤ (w (A j) * w b) * (R * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hK _ _) (hK _ _) (norm_nonneg _) hR)
          (mul_nonneg (hw₀ _) (hw₀ _))
      _ = _ := by ring
  change (∑' B : Fin m → X, ∏ j, G j (B j)) = _
  rw [(Auxiliary170.hasSum_prod_coeff G hG).tsum_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [G, kernelCompose, mul_assoc, tsum_mul_left]
  congr 1
  exact tsum_congr fun x => by ring

private theorem uniformTrace_two_hermitian {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : Summable w) (K : X → X → ℂ) (R : ℝ) (hR : ∀ x y, ‖K x y‖ ≤ R)
    (hK : ∀ x y, conj (K x y) = K y x) :
    uniformTrace 2 w K = ((kernelEnergy w K).toReal : ℂ) := by
  let E := Fin.consEquiv (fun _ : Fin 2 => X)
  let e := (Equiv.refl X).prodCongr (Equiv.funUnique (Fin 1) X).symm |>.trans E
  let D (p : X × X) := (w p.1 : ℂ) * K p.1 p.2 * ((w p.2 : ℂ) * K p.2 p.1)
  have hEq (p : X × X) : (∏ j : Fin 2, (w (e p j) : ℂ) * K (e p j) (e p (j+1))) = D p := by
    rw [Fin.prod_univ_two]
    rfl
  have hs : Summable D :=
    (e.summable_iff.mpr ((bounded_cycle_summable w hw₀ hw (fun (_ : Fin 2) => K) R (fun _ => hR)).of_norm)).congr hEq
  unfold uniformTrace kernelEnergy
  rw [← e.tsum_eq]
  simp_rw [hEq, hs.tsum_prod' fun x => hs.prod_factor x]
  have hp (x y : X) : ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (by simp)
  have hrow (x : X) : (∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2) ≠ ⊤ := by
    have hw' : (∑' y, ENNReal.ofReal (w y)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hw₀ hw]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := _) (ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r := w x)) (ENNReal.ofReal_ne_top (r := R^2))) hw') ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    rw [mul_right_comm, ← Auxiliary214.ofReal_norm_sq]
    exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hR x y) _)) _) _
  rw [ENNReal.tsum_toReal_eq hrow, Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_toReal_eq (hp x), Complex.ofReal_tsum]
  refine tsum_congr fun y => ?_
  simp only [D, ← Auxiliary214.ofReal_norm_sq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw₀ _), ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_mul]
  rw [← hK x y, mul_assoc, mul_left_comm (K x y), Complex.mul_conj, ← Complex.sq_norm]
  ring

private theorem squareSize_pair_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (u v : X → ℂ) :
    ‖Auxiliary77.pairing w u v‖ₑ ≤ Auxiliary170.halfPow (squareSize w u) * Auxiliary170.halfPow (squareSize w v) := by
  unfold Auxiliary77.pairing
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have hh (x) : ‖(w x : ℂ)‖ₑ = ENNReal.ofReal (w x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hw₀ x)]
  have hc (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by simp only [← ofReal_norm, Complex.norm_conj]
  simp only [eNorm_mul, hc, hh]
  let p x := Auxiliary170.halfPow (ENNReal.ofReal (w x))
  have h := Auxiliary170.schwarz (fun x => p x * ‖u x‖ₑ) (fun x => p x * ‖v x‖ₑ)
  simp only [mul_pow, p, Auxiliary170.halfSq, squareSize] at h ⊢
  refine (le_of_eq (tsum_congr fun x => ?_)).trans h
  calc
    _ = (Auxiliary170.halfPow (ENNReal.ofReal (w x))) ^ 2 * ‖u x‖ₑ * ‖v x‖ₑ := by rw [Auxiliary170.halfSq]
    _ = _ := by rw [sq]; ac_rfl

private theorem squareSize_real {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (u : X → ℂ) (hu : Auxiliary77.sqIntegrable w u) :
    squareSize w u = ENNReal.ofReal (∑' x, w x * ‖u x‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hw₀ x) (sq_nonneg _)) hu]
  exact tsum_congr fun x => by
    rw [ENNReal.ofReal_mul (hw₀ x), Auxiliary214.ofReal_norm_sq]

private theorem squareSize_summable {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (u : X → ℂ) (hu : squareSize w u < ⊤) : Auxiliary77.sqIntegrable w u := by
  have hsum x : ENNReal.ofReal (w x * ‖u x‖ ^ 2) = ENNReal.ofReal (w x) * ‖u x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_mul (hw₀ x), Auxiliary214.ofReal_norm_sq]
  have hf : (∑' x, ENNReal.ofReal (w x * ‖u x‖^2)) ≠ ⊤ := by simpa only [hsum, squareSize] using hu.ne
  exact (ENNReal.summable_toReal hf).congr fun x => ENNReal.toReal_ofReal (mul_nonneg (hw₀ x) (sq_nonneg _))

private theorem kernelCompose_action {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (K J : X → X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x y, ‖K x y‖ ≤ M) (hJ : ∀ x y, ‖J x y‖ ≤ M)
    (v : X → ℂ) (hv : Auxiliary77.sqIntegrable w v) (x : X) :
    Auxiliary77.operate w (kernelCompose w K J) v x = Auxiliary77.operate w K (Auxiliary77.operate w J v) x := by
  let G (y z : X) := (w y : ℂ) * K x y * ((w z : ℂ) * J y z * v z)
  have hn (y z : X) : ‖G y z‖ ≤ w y * (w z * ‖v z‖) * M^2 := by
    simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ _)]
    calc
      _ = w y * (w z * ‖v z‖) * (‖K x y‖ * ‖J y z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul (hK x y) (hJ y z) (norm_nonneg _) hM).trans_eq
          (sq M).symm) (mul_nonneg (hw₀ y) (mul_nonneg (hw₀ z) (norm_nonneg _)))
  have hs : Summable (Function.uncurry G) := Summable.of_norm (Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => hn p.1 p.2)
    ((hw.summable.mul_of_nonneg (Auxiliary77.l1_of_l2 hw₀ hw hv) hw₀
      (fun _ => mul_nonneg (hw₀ _) (norm_nonneg _))).mul_right (M^2)))
  unfold Auxiliary77.operate kernelCompose
  simp_rw [← tsum_mul_left]
  rw [← hs.tsum_comm]
  refine tsum_congr fun z => ?_
  simp only [G, ← tsum_mul_right]
  refine tsum_congr fun y => ?_
  ring

private theorem kernelCompose_hermitian {X : Type*} (w : X → ℝ) (K : X → X → ℂ)
    (hK : ∀ x y, conj (K x y) = K y x) (x y : X) :
    conj (kernelCompose w K K x y) = kernelCompose w K K y x := by
  rw [kernelCompose, Complex.conj_tsum]
  refine tsum_congr fun z => ?_
  simp only [map_mul, Complex.conj_ofReal, hK]
  ring

private theorem kernel_square_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (K : X → X → ℂ) (v : X → ℂ) :
    squareSize w (Auxiliary77.operate w K v) ≤ kernelEnergy w K * squareSize w v := by
  change (∑' x, ENNReal.ofReal (w x) * ‖Auxiliary77.operate w K v x‖ₑ ^ 2) ≤
    (∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2) * squareSize w v
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  have h := squareSize_pair_bound w hw₀ (fun y => conj (K x y)) v
  simp only [Auxiliary77.pairing, starRingEnd_self_apply, squareSize, ← ofReal_norm, Complex.norm_conj] at h
  have hb := pow_le_pow_left' h 2
  simp only [mul_pow, Auxiliary170.halfSq, ofReal_norm] at hb
  calc
    _ ≤ ENNReal.ofReal (w x) * ((∑' y, ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2) * squareSize w v) :=
      mul_le_mul_right hb _
    _ = _ := by simp only [mul_assoc, ENNReal.tsum_mul_left]

private theorem kernel_square_root_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (K : X → X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x y, ‖K x y‖ ≤ M) (hHerm : ∀ x y, conj (K x y) = K y x)
    (R : ℝ≥0∞)
    (h : ∀ v, squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (kernelCompose w K K) v) ≤ (R^2)^2 * squareSize w v)
    (v : X → ℂ) (hv : squareSize w v < ⊤) :
    squareSize w (Auxiliary77.operate w K v) ≤ R^2 * squareSize w v := by
  have hv' := squareSize_summable w hw₀ v hv
  have hKv := (Auxiliary77.output_l2_bound hw₀ hw hK hv').1
  let Kv := Auxiliary77.operate w K v
  have hself : ‖Auxiliary77.pairing w Kv Kv‖ₑ = squareSize w Kv := by
    rw [Auxiliary77.pairing_self, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun x =>
      mul_nonneg (hw₀ x) (sq_nonneg _)), ← squareSize_real w hw₀ Kv hKv]
  have hcomp := funext (kernelCompose_action w hw₀ hw K K hM hK hK v hv')
  change squareSize w Kv ≤ _
  rw [← hself, ← Auxiliary77.pair_operator hw₀ hw hK hv' hKv (fun i j => hHerm j i), ← hcomp]
  refine (squareSize_pair_bound w hw₀ v _).trans ?_
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow (h v hv) (by norm_num : (0:ℝ) ≤ 1/2)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  change Auxiliary170.halfPow (squareSize w v) * (R^2 * Auxiliary170.halfPow (squareSize w v)) = _
  rw [mul_left_comm, ← sq, Auxiliary170.halfSq]

private noncomputable def dyadicKernel {X : Type*} (w : X → ℝ) : ℕ → (X → X → ℂ) → X → X → ℂ
  | 0, K => K
  | n+1, K => dyadicKernel w n (kernelCompose w K K)

private theorem kernel_power_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (n : ℕ) (K : X → X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x y, ‖K x y‖ ≤ M) (hHerm : ∀ x y, conj (K x y) = K y x)
    (R : ℝ≥0∞) (h : kernelEnergy w (dyadicKernel w n K) ≤ R ^ (2^(n+1) : ℕ))
    (v : X → ℂ) (hv : squareSize w v < ⊤) :
    squareSize w (Auxiliary77.operate w K v) ≤ R^2 * squareSize w v := by
  induction n generalizing K M R v with
  | zero =>
    exact (kernel_square_bound w hw₀ K v).trans (mul_le_mul_left (by simpa [dyadicKernel] using h) _)
  | succ n ih =>
    apply kernel_square_root_bound w hw₀ hw K hM hK hHerm R _ v hv
    intro u hu
    refine ih (kernelCompose w K K) (sq_nonneg M) (kernelCompose_bound w hw₀ hw K K hM hK hK)
      (kernelCompose_hermitian w K hHerm) (R^2) ?_ u hu
    simpa only [dyadicKernel, ← pow_mul, pow_succ' 2 (n+1)] using h

private theorem kernelEnergy_le_bounded {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (K : X → X → ℂ) {M : ℝ} (hK : ∀ x y, ‖K x y‖ ≤ M) :
    kernelEnergy w K ≤ ENNReal.ofReal (M^2) := by
  have hsum : (∑' x, ENNReal.ofReal (w x)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw₀ hw.summable, hw.tsum_eq, ENNReal.ofReal_one]
  unfold kernelEnergy
  calc
    _ ≤ ∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ENNReal.ofReal (M^2) :=
      by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul_right ?_ _
        rw [← Auxiliary214.ofReal_norm_sq]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK x y) _)
    _ = _ := by simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hsum, one_mul]

private theorem dyadicTrace_energy {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (n : ℕ) (K : X → X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x y, ‖K x y‖ ≤ M) (hHerm : ∀ x y, conj (K x y) = K y x) :
    letI : NeZero (2^(n+1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
    ‖uniformTrace (2^(n+1)) w K‖ₑ = kernelEnergy w (dyadicKernel w n K) := by
  induction n generalizing K M with
  | zero =>
    change ‖uniformTrace 2 w K‖ₑ = kernelEnergy w K
    rw [uniformTrace_two_hermitian w hw₀ hw.summable K M hK hHerm,
      Auxiliary93.enorm_real _ ((kernelEnergy_le_bounded w hw₀ hw K hK).trans_lt ENNReal.ofReal_lt_top).ne]
  | succ n ih =>
    have hNZ : NeZero (2^(n+1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
    have hDouble := uniformTrace_double (m := 2^(n+1)) w hw₀ hw.summable K M hM hK
    have hHalf := ih (kernelCompose w K K) (sq_nonneg M)
      (kernelCompose_bound w hw₀ hw K K hM hK hK) (kernelCompose_hermitian w K hHerm)
    simpa only [dyadicKernel, pow_succ' 2 (n+1)] using (congrArg (fun z : ℂ => ‖z‖ₑ) hDouble).trans hHalf

open Auxiliary1208 (Freq)
variable {L : ℕ} {β : ℝ≥0}

private noncomputable abbrev ordinaryCut (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  mask L β (ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ))) (fun _ => 1) (ordinaryBlock L β θ)

private theorem power_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : letI : NeZero (2^(n+1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
         ‖uniformTrace (2^(n+1)) (wt L β) (ordinaryCut L β θ)‖ₑ ≤ ENNReal.ofReal (r^(2^(n+1) : ℕ))) :
    Op L β θ (ordinaryCut L β θ) r := by
  let K := ordinaryCut L β θ
  have hk : Bdd (ordinaryBlock L β θ) := by
    simpa only [act_zero] using act_bdd hL hb θ zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  obtain ⟨D, hd, hD⟩ := hk.masked (ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ)))
    (M := fun _ => 1) zero_le_one (fun _ => by simp)
  have hh (A C : Auxiliary170.Shape) : conj (K A C) = K C A := by
    simp only [K, ordinaryCut, mask, sandwich, bare_coef hL hb, Auxiliary1283.coef_eq, one_mul]
    split_ifs with h g g
    · exact Auxiliary77.kernel_hermitian ..
    · exact (g h.symm).elim
    · exact (h g.symm).elim
    · simp
  have hn (A) : 0 ≤ wt L β A := ENNReal.toReal_nonneg
  have hw : HasSum (wt L β) 1 := shapeWeight_sum hb
  let _ : NeZero (2^(n+1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have htr : kernelEnergy (wt L β) (dyadicKernel (wt L β) n K) ≤
      ENNReal.ofReal r ^ (2^(n+1) : ℕ) := by
    rw [← dyadicTrace_energy _ hn hw n K hd hD hh, ← ENNReal.ofReal_pow hr]
    exact h
  exact fun v _ _ hv => kernel_power_bound _ hn hw n K hd hD hh _ htr v hv

private theorem integrated_energy (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ θ, energy L β (ordinaryBlock L β θ) ∂nuMeasure L β) ≤
      ENNReal.ofReal ((1 / flowG L β ^ 2)^2) * ∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β := by
  let c (A B : Auxiliary170.Shape) (z : Site) := Auxiliary2974.WideBallTraceWordExpansion.weightedContact L β
    (fun _ => 1) (fun _ => 1) A.val (z +ᵥ B.val)
  have hc A B z : c A B z ≤ ENNReal.ofReal (1 * exteriorMajorant L β A.val B.val z) := by
    rw [one_mul]
    refine le_trans ?_ (kernel_le_exteriorMajorant hL hb A B z)
    exact (weighted_contact_le hb (fun _ => 1) (M := 1) (fun _ => le_rfl)
      (fun _ => 1) (fun _ => le_rfl) A.val (z +ᵥ B.val)).trans_eq (one_mul _)
  refine le_trans ?_ (normalized_exterior_energy hL hb zero_le_one c hc)
  apply lintegral_mono
  intro θ
  unfold energy kernelEnergy
  simp only [real_prob hb]
  exact tsum_le_tsum fun A => tsum_le_tsum fun B => le_of_eq (by
    simp only [ordinaryBlock, weightedBlock, smul_eq_mul, c, mul_comm (mFourier _ θ)])

-- The exterior trace hypothesis at the higher rank is for the plain capped kernel.
private theorem bare_trace {r : ℕ} [NeZero r] (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    uniformTrace r (wt L β) (ordinaryCut L β θ) =
      ∑' A : Fin r → Auxiliary170.Shape, ∏ j, ((Auxiliary170.prob L β (A j)).toReal : ℂ) *
        (if boundaryOverlapWeight L β (A j).val ≤ ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ)) ∧
            boundaryOverlapWeight L β (A (j+1)).val ≤ ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ))
         then ∑' z, Auxiliary170.term L β θ 0 (fun _ => 1) (A j) (A (j+1)) z else 0) := by
  exact tsum_congr fun A => Finset.prod_congr rfl fun i _ => by
    have eq : ordinaryBlock L β θ = Auxiliary77.kernel L β θ := (bare_coef hL hb θ).trans
      (funext fun A => funext fun C => Auxiliary1283.coef_eq L β θ A C)
    unfold ordinaryCut mask sandwich
    rw [eq, one_mul, Auxiliary1283.bare_term hb]
    dsimp only
    split_ifs <;> rfl

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
