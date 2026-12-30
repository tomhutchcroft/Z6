/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Staging/LatticeFourier.lean (perclib_research)
  Author: Tejas Oke.
* lean/Z6/Staging/RootedMomentTree.lean (perclib_research)
  Author: Tejas Oke.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Proofs.RootedTestTreeNormAux
import Z6.Concentration.FourierTree
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.EarlierClusterAttachmentException
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-! # Rooted tested tree norm -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

universe u

namespace Z6
namespace Auxiliary342

variable {d : Type*} [Fintype d]

private theorem mFourier_apply_neg (n : d → ℤ) (k : UnitAddTorus d) :
    mFourier n (-k) = conj (mFourier n k) := by
  have h := mFourier_apply_add n k (-k)
  rw [add_neg_cancel] at h
  have h0 : mFourier n (0 : UnitAddTorus d) = 1 := by
    simp [mFourier]
  have hn : conj (mFourier n k) * mFourier n k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mFourier_apply]
    simp
  calc mFourier n (-k) = conj (mFourier n k) * (mFourier n k * mFourier n (-k)) := by
        rw [← mul_assoc, hn, one_mul]
    _ = conj (mFourier n k) := by rw [← h, h0, mul_one]

private theorem continuous_tsum_smul_mFourier {f : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) :
    Continuous fun k : UnitAddTorus d => ∑' x, f x • mFourier x k :=
  continuous_tsum (fun x => (mFourier x).continuous.const_smul (f x)) hf
    fun x k => by simp

private theorem tsum_smul_mFourier_zero (f : (d → ℤ) → ℂ) :
    ∑' x, f x • mFourier x (0 : UnitAddTorus d) = ∑' x, f x := by
  simp [mFourier]

private theorem tsum_tsum_mul_smul_mFourier {f h : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    (hh : Summable fun x => ‖h x‖) (k : UnitAddTorus d) :
    ∑' x, (∑' y, f y * h (x - y)) • mFourier x k =
      (∑' x, f x • mFourier x k) * ∑' x, h x • mFourier x k := by
  have hf' : Summable fun x => ‖f x • mFourier x k‖ := by simpa [norm_smul] using hf
  have hh' : Summable fun x => ‖h x • mFourier x k‖ := by simpa [norm_smul] using hh
  rw [tsum_mul_tsum_of_summable_norm hf' hh']
  let e : (d → ℤ) × (d → ℤ) ≃ (d → ℤ) × (d → ℤ) :=
    ⟨fun q => (q.2, q.1 - q.2), fun p => (p.1 + p.2, p.1), fun q => by simp,
      fun p => by simp⟩
  have hs : Summable fun p : (d → ℤ) × (d → ℤ) =>
      (f p.1 • mFourier p.1 k) * (h p.2 • mFourier p.2 k) :=
    summable_mul_of_summable_norm hf' hh'
  have hs' : Summable fun c => (f (e c).1 • mFourier (e c).1 k) * (h (e c).2 • mFourier (e c).2 k) :=
    (e.summable_iff).2 hs
  rw [← e.tsum_eq, hs'.tsum_prod]
  refine tsum_congr fun x => ?_
  rw [smul_eq_mul, ← tsum_mul_right]
  refine tsum_congr fun y => ?_
  simp only [e, Equiv.coe_fn_mk, smul_eq_mul]
  rw [show x = y + (x - y) by abel, mFourier_add, add_sub_cancel_left]
  ring

private theorem integral_character (n : d → ℤ) :
    ∫ l : UnitAddTorus d, mFourier n l = if n = 0 then 1 else 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier n 0
  classical
  simpa [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, mFourier,
    Pi.single_apply, eq_comm] using h

private theorem integral_mFourier_mul_mFourier (x y : d → ℤ) (k : UnitAddTorus d) :
    ∫ l : UnitAddTorus d, mFourier x l * mFourier y (-l + k) =
      if x = y then mFourier y k else 0 := by
  have h : ∀ l : UnitAddTorus d, mFourier x l * mFourier y (-l + k) =
      mFourier y k * mFourier (x - y) l := by
    intro l
    rw [mFourier_apply_add, mFourier_apply_neg, sub_eq_add_neg, mFourier_add, mFourier_neg]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_character]
  by_cases hxy : x = y <;> simp [hxy, sub_eq_zero]

private theorem tsum_mul_smul_mFourier {f h : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    (hh : Summable fun x => ‖h x‖) (k : UnitAddTorus d) :
    ∑' x, (f x * h x) • mFourier x k =
      ∫ l, (∑' x, f x • mFourier x l) * ∑' x, h x • mFourier x (-l + k) := by
  set F : (d → ℤ) × (d → ℤ) → UnitAddTorus d → ℂ :=
    fun p l => (f p.1 • mFourier p.1 l) * (h p.2 • mFourier p.2 (-l + k)) with hF
  have hnorm : ∀ p l, ‖F p l‖ = ‖f p.1‖ * ‖h p.2‖ := by
    intro p l; simp [hF]
  have hsn : Summable fun p : (d → ℤ) × (d → ℤ) => ‖f p.1‖ * ‖h p.2‖ := by
    simpa using hf.mul_norm hh
  have hcont : ∀ p, Continuous (F p) := fun p => by
    simp only [hF]; fun_prop
  have hint : ∀ p, Integrable (F p) := fun p =>
    (hcont p).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hinorm : ∀ p, ∫ l, ‖F p l‖ = ‖f p.1‖ * ‖h p.2‖ := by
    intro p; simp [hnorm, probReal_univ]
  have hpt : ∀ l, (∑' x, f x • mFourier x l) * ∑' x, h x • mFourier x (-l + k) =
      ∑' p, F p l := by
    intro l
    exact tsum_mul_tsum_of_summable_norm (by simpa [norm_smul] using hf)
      (by simpa [norm_smul] using hh)
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hint (by simpa only [hinorm] using hsn)]
  have hval : ∀ p : (d → ℤ) × (d → ℤ), ∫ l, F p l =
      if p.1 = p.2 then (f p.1 * h p.2) • mFourier p.2 k else 0 := by
    intro p
    have : ∀ l, F p l = (f p.1 * h p.2) * (mFourier p.1 l * mFourier p.2 (-l + k)) := by
      intro l; simp only [hF, smul_eq_mul]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_mFourier_mul_mFourier]
    split_ifs <;> simp
  simp_rw [hval]
  have hs : Summable fun p : (d → ℤ) × (d → ℤ) =>
      if p.1 = p.2 then (f p.1 * h p.2) • mFourier p.2 k else 0 := by
    refine Summable.of_norm_bounded hsn fun p => ?_
    split_ifs
    · simp
    · simp only [norm_zero]; positivity
  rw [hs.tsum_prod]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single x fun y hy => by simp [Ne.symm hy]]
  simp

private abbrev Torus := UnitAddTorus (Fin 6)

private theorem extend_sum (τ f : Site → ℝ≥0∞) :
    ∑' y, extend τ f y = (∑' x, τ x) * ∑' x, f x := by
  unfold extend
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_right, ← (Equiv.subLeft x).tsum_eq]
  simp

private theorem extend_ne_top {τ f : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hf : ∑' x, f x ≠ ⊤) : ∑' y, extend τ f y ≠ ⊤ := by
  rw [extend_sum]
  exact ENNReal.mul_ne_top hτ hf

private theorem product_ne_top {f g : Site → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) : ∑' x, (f * g) x ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hg)
  simp only [Pi.mul_apply]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun x => mul_le_mul' (le_tsum f x) le_rfl

private theorem branch_ne_top {τ g : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) : ∀ t, ∑' y, branch τ g t y ≠ ⊤
  | .of _ => extend_ne_top hτ hg
  | .mul t u => extend_ne_top hτ (product_ne_top (branch_ne_top hτ hg t) (branch_ne_top hτ hg u))

private noncomputable def fourier (f : Site → ℝ≥0∞) (k : Torus) : ℂ :=
  ∑' x, ((f x).toReal : ℂ) • mFourier x k

private theorem summable_norm_toReal {a : Site → ℝ≥0∞} (ha : ∑' x, a x ≠ ⊤) :
    Summable fun x => ‖((a x).toReal : ℂ)‖ := by
  simpa using ENNReal.summable_toReal ha

private theorem ofReal_toReal_tsum {a : Site → ℝ≥0∞} (ha : ∑' x, a x ≠ ⊤) :
    (((∑' x, a x).toReal : ℝ) : ℂ) = ∑' x, ((a x).toReal : ℂ) := by
  rw [ENNReal.tsum_toReal_eq (fun x => ne_top_of_tsum_ne_top ha x), Complex.ofReal_tsum]

private theorem fourier_zero {a : Site → ℝ≥0∞} (ha : ∑' x, a x ≠ ⊤) :
    ‖fourier a 0‖ₑ = ∑' x, a x := by
  rw [fourier, tsum_smul_mFourier_zero, ← ofReal_toReal_tsum ha, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

private theorem fourier_extend {τ f : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hτsymm : ∀ x, τ (-x) = τ x) (hf : ∑' x, f x ≠ ⊤) (k : Torus) :
    fourier (extend τ f) k = fourier τ k * fourier f k := by
  rw [fourier, fourier, fourier, mul_comm,
    ← tsum_tsum_mul_smul_mFourier (summable_norm_toReal hf) (summable_norm_toReal hτ)]
  refine tsum_congr fun y => ?_
  unfold extend
  rw [ofReal_toReal_tsum (ne_top_of_tsum_ne_top (extend_ne_top hτ hf) y)]
  congr 1
  refine tsum_congr fun x => ?_
  rw [ENNReal.toReal_mul, Complex.ofReal_mul, ← neg_sub y x, hτsymm, mul_comm]

private theorem fourier_product {f g : Site → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) (k : Torus) :
    fourier (f * g) k = ∫ l, fourier f l * fourier g (-l + k) := by
  simp only [fourier, Pi.mul_apply, ENNReal.toReal_mul, Complex.ofReal_mul]
  exact tsum_mul_smul_mFourier (summable_norm_toReal hf) (summable_norm_toReal hg) k

private theorem fourier_scale (a : ℝ≥0∞) (f : Site → ℝ≥0∞) (k : Torus) :
    fourier (fun x => a * f x) k = (a.toReal : ℂ) * fourier f k := by
  unfold fourier
  rw [← tsum_mul_left]
  simp only [ENNReal.toReal_mul, Complex.ofReal_mul, smul_eq_mul, mul_assoc]

private noncomputable def torusConv (f g : Torus → ℝ) : Torus → ℝ :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem continuous_torusConv {f g : Torus → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (torusConv f g) :=
  (HasCompactSupport.of_compactSpace g).continuous_convolution_right _
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)).locallyIntegrable hg

private theorem norm_integral_le_conv {a b : Torus → ℂ} {A B : Torus → ℝ}
    (hA : ∀ k, ‖a k‖ ≤ A k) (hB : ∀ k, ‖b k‖ ≤ B k)
    (hAc : Continuous A) (hBc : Continuous B) (k : Torus) :
    ‖∫ l, a l * b (-l + k)‖ ≤ torusConv A B k := by
  rw [torusConv, convolution]
  change ‖∫ l, a l * b (-l + k)‖ ≤ ∫ l, A l * B (k - l)
  simp_rw [sub_eq_add_neg, add_comm k]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Eventually.of_forall fun l => ?_)
  · exact (hAc.mul (hBc.comp (by fun_prop))).integrable_of_hasCompactSupport (.of_compactSpace _)
  · change ‖a l * b (-l + k)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA _))

private noncomputable def absFourier (f : Site → ℝ≥0∞) (k : Torus) : ℝ :=
  ‖fourier f k‖

private theorem continuous_absFourier {f : Site → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    Continuous (absFourier f) :=
  (continuous_tsum_smul_mFourier (summable_norm_toReal hf)).norm

private theorem continuous_branchTransform {E : Torus → ℝ} {F : PUnit.{u+1} → Torus → ℝ}
    (hE : Continuous E) (hF : ∀ i, Continuous (F i)) :
    ∀ t : FreeMagma PUnit.{u+1}, Continuous (branchTransform E F t) := by
  intro t
  induction t using FreeMagma.recOnMul with
  | ih1 i => exact hE.mul (hF i)
  | ih2 t u ht hu => exact hE.mul (continuous_torusConv ht hu)

private theorem branch_fourier_le {τ g : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hs : ∀ x, τ (-x) = τ x) (hg : ∑' x, g x ≠ ⊤) (t : FreeMagma PUnit.{u+1}) (k : Torus) :
    absFourier (branch τ g t) k ≤ branchTransform (absFourier τ) (fun _ => absFourier g) t k := by
  induction t using FreeMagma.recOnMul generalizing k with
  | ih1 i =>
    simp [branch, Auxiliary25.branchTransform_of, absFourier, fourier_extend hτ hs hg]
  | ih2 t u ht hu =>
    have h₁ := branch_ne_top hτ hg t
    have h₂ := branch_ne_top hτ hg u
    rw [Auxiliary25.branchTransform_mul, Pi.mul_apply, ← FreeMagma.mul_eq, branch, absFourier,
      fourier_extend hτ hs (product_ne_top h₁ h₂), norm_mul, fourier_product h₁ h₂]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_conv ht hu
        (continuous_branchTransform (continuous_absFourier hτ) (fun _ => continuous_absFourier hg) t)
        (continuous_branchTransform (continuous_absFourier hτ) (fun _ => continuous_absFourier hg) u) k)
      (norm_nonneg _)

private theorem spine_fold_le {τ g : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hs : ∀ x, τ (-x) = τ x) (hg : ∑' x, g x ≠ ⊤) (ts : List (FreeMagma PUnit.{u+1}))
    (f : Site → ℝ≥0∞) (hf : ∑' x, f x ≠ ⊤) (A : Torus → ℝ) (hA : Continuous A)
    (hle : ∀ k, absFourier f k ≤ A k) :
    let b := branchTransform (absFourier τ) (fun _ : PUnit.{u+1} => absFourier g)
    let p := ts.foldl (fun f u => extend τ (f * branch τ g u)) f
    (∑' x, p x ≠ ⊤) ∧
      ∀ k, absFourier p k ≤
        ts.foldl (fun P u => absFourier τ * torusConv P (b u)) A k := by
  induction ts generalizing f A with
  | nil => exact ⟨hf, hle⟩
  | cons u us ih =>
    simp only [List.foldl_cons]
    have h₁ := branch_ne_top hτ hg u
    have h₂ := product_ne_top hf h₁
    have hcu := continuous_branchTransform (continuous_absFourier hτ)
      (fun _ => continuous_absFourier hg) u
    refine ih _ (extend_ne_top hτ h₂) _ ((continuous_absFourier hτ).mul
      (continuous_torusConv hA hcu)) fun k => ?_
    rw [absFourier, fourier_extend hτ hs h₂, norm_mul, fourier_product hf h₁, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_conv hle
      (branch_fourier_le hτ hs hg u) hA hcu k) (norm_nonneg _)

private theorem spine_le_integral {τ g : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤)
    (hs : ∀ x, τ (-x) = τ x) (hg : ∑' x, g x ≠ ⊤) (t : FreeMagma PUnit.{u+1})
    (ts : List (FreeMagma PUnit.{u+1})) :
    spine τ g t ts 0 ≤
      ∫⁻ k, ENNReal.ofReal
        (ts.foldl
          (fun P u => absFourier τ *
            torusConv P (branchTransform (absFourier τ) (fun _ : PUnit.{u+1} => absFourier g) u))
          (fun k => absFourier τ 0 * absFourier τ k *
            branchTransform (absFourier τ) (fun _ : PUnit.{u+1} => absFourier g) t k) k) := by
  have hmass : absFourier τ 0 = (∑' x, τ x).toReal := by
    have h := congrArg ENNReal.toReal (fourier_zero hτ)
    simpa [absFourier] using h
  have hbt := branch_ne_top hτ hg t
  have hbase : ∑' y, (∑' x, τ x) * extend τ (branch τ g t) y ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hτ (extend_ne_top hτ hbt)
  have hct := continuous_branchTransform (continuous_absFourier hτ)
    (fun _ => continuous_absFourier hg) t
  have h := spine_fold_le hτ hs hg ts _ hbase
    (fun k => absFourier τ 0 * absFourier τ k *
      branchTransform (absFourier τ) (fun _ : PUnit.{u+1} => absFourier g) t k)
    ((continuous_const.mul (continuous_absFourier hτ)).mul hct) (fun k => by
      rw [absFourier, fourier_scale, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, fourier_extend hτ hs hbt, norm_mul,
        hmass, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (branch_fourier_le hτ hs hg t k) (norm_nonneg _))
        ENNReal.toReal_nonneg)
  change (∑' x, spine τ g t ts x ≠ ⊤) ∧ _ at h
  have hfin := ne_top_of_tsum_ne_top h.1 0
  have hinv : ∫ k, fourier (spine τ g t ts) k = ((spine τ g t ts 0).toReal : ℂ) := by
    have h' := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
      (summable_norm_toReal h.1) (0 : Site)
    simpa [fourier, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, mFourier]
      using h'
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal hfin, ← Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ← Complex.norm_real, ← hinv, ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun k => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h.2 k))

private theorem tests_holder {q : ℝ} (hq : 2 < q) :
    (ENNReal.ofReal (q / 2)).HolderConjugate (ENNReal.ofReal (q / (q - 2))) := by
  have hqpos : 0 < q := by linarith
  have h₂ : 0 < q - 2 := by linarith
  constructor
  rw [Auxiliary25.ofReal_inv (by positivity), Auxiliary25.ofReal_inv (div_pos hqpos h₂),
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one, ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

private theorem test_fourier_holder {q : ℝ} (hq : 2 < q) (hq₄ : q ≤ 4)
    {τ g : Site → ℝ≥0∞} (hτ : ∑' x, τ x ≠ ⊤) (hg : ∑' x, g x ≠ ⊤) :
    eLpNorm (absFourier τ * absFourier g) (ENNReal.ofReal (q / (q - 1))) volume ≤
      eLpNorm (absFourier τ) (ENNReal.ofReal q) volume *
        eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / 2)) Measure.count := by
  let := Auxiliary25.holderTriple_mid hq
  let := tests_holder hq
  have hp : ENNReal.ofReal (q / 2) ≤ 2 := by
    exact_mod_cast (show q / 2 ≤ 2 by linarith)
  refine (Auxiliary25.eLpNorm_mul_le_of_holderTriple (p := ENNReal.ofReal q)
    (q := ENNReal.ofReal (q / (q - 2))) (continuous_absFourier hτ).aestronglyMeasurable
    (continuous_absFourier hg).aestronglyMeasurable).trans ?_
  gcongr
  have h := eLpNorm_tsum_smul_mFourier_le (q := ENNReal.ofReal (q / (q - 2)))
    (summable_norm_toReal hg) hp
  have hF : AEStronglyMeasurable (fourier g) volume :=
    (continuous_tsum_smul_mFourier (summable_norm_toReal hg)).aestronglyMeasurable
  rw [show absFourier g = fun k => ‖fourier g k‖ from rfl, eLpNorm_norm _ hF]
  refine h.trans_eq ?_
  exact eLpNorm_congr_norm_ae .of_discrete .of_discrete (.of_forall fun x => by simp)

private theorem lift_constant (a : ℝ≥0∞) (t : FreeMagma PUnit.{u+1}) :
    FreeMagma.lift (fun _ : PUnit.{u+1} => a) t = a ^ t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 t u ht hu => simp [ht, hu, pow_add]

private theorem attachment_product (ts : List (FreeMagma PUnit.{u+1})) (a : ℝ≥0∞) :
    (ts.map (fun t => a ^ t.length)).prod = a ^ (ts.map FreeMagma.length).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih, pow_add]

private theorem test_sum_measurable (g : Site → ℝ≥0∞) :
    Measurable (fun p : Set Site × Site => testedSum g p.1 p.2) := by
  classical
  change Measurable (fun p : Set Site × Site => ∑' v : p.1, g (v.1 - p.2))
  have heq (p : Set Site × Site) :
      (∑' v : p.1, g (v.1 - p.2)) = ∑' v, p.1.indicator (fun x => g (x - p.2)) v :=
    tsum_subtype p.1 (fun x : Site => g (x - p.2))
  simp_rw [heq]
  refine Measurable.tsum fun v => ?_
  have he : (fun p : Set Site × Site => p.1.indicator (fun x => g (x - p.2)) v) =
      {p : Set Site × Site | v ∈ p.1}.indicator (fun p => g (v - p.2)) := by
    funext p
    by_cases h : v ∈ p.1 <;> simp [Set.indicator, h]
  rw [he]
  exact ((measurable_of_countable (fun w => g (v - w))).comp measurable_snd).indicator
    (measurable_fst (measurableSet_mem v))

/-- Pass from summable tests to pointwise finite tests by exhausting the lattice. -/
private theorem integral_test_pow_le {L : ℕ} {β : ℝ≥0} (n : ℕ)
    (g : Site → ℝ≥0∞) (hg : ∀ x, g x < ⊤) (B : ℝ≥0∞)
    (hb : ∀ f : Site → ℝ≥0∞, (∀ x, f x ≤ g x) → (∑' x, f x ≠ ⊤) →
      ∫⁻ p, testedSum f p.1 p.2 ^ n ∂rootedLaw L β ≤ B) :
    ∫⁻ p, testedSum g p.1 p.2 ^ n ∂rootedLaw L β ≤ B := by
  classical
  let K := (Set.to_countable (Set.univ : Set Site)).finiteExhaustion
  let gK (i : ℕ) : Site → ℝ≥0∞ := (K i).indicator g
  have hmono : Monotone gK := fun i j hij x => Set.indicator_le_indicator_of_subset (K.mono hij) (fun _ => bot_le) x
  have hle (i : ℕ) (x : Site) : gK i x ≤ g x := Set.indicator_le_self' (fun _ _ => bot_le) x
  have hsum (i : ℕ) : ∑' x, gK i x ≠ ⊤ := by
    let : Fintype (K i) := (K.finite i).fintype
    change (∑' x, (K i).indicator g x) ≠ ⊤
    rw [← tsum_subtype (K i) g, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun x _ => (hg x).ne
  have htest (p : Set Site × Site) : testedSum g p.1 p.2 = ⨆ i, testedSum (gK i) p.1 p.2 := by
    change (∑' v : p.1, g (v.1 - p.2)) = ⨆ i, ∑' v : p.1, gK i (v.1 - p.2)
    apply le_antisymm _ (iSup_le fun i => tsum_le_tsum fun v => hle i (v.1 - p.2))
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hcover : ∀ v : p.1, ∃ i, (v.1 - p.2) ∈ K i := fun v =>
      Set.mem_iUnion.1 (by rw [K.iUnion_eq]; trivial)
    choose i hi using hcover
    let j := s.sup i
    have he (v : p.1) (hv : v ∈ s) : gK j (v.1 - p.2) = g (v.1 - p.2) :=
      Set.indicator_of_mem (K.mono (Finset.le_sup hv) (hi v)) _
    calc
      _ = ∑ v ∈ s, gK j (v.1 - p.2) := Finset.sum_congr rfl fun v hv => (he v hv).symm
      _ ≤ testedSum (gK j) p.1 p.2 := sum_le_tsum _
      _ ≤ _ := le_iSup (fun i => testedSum (gK i) p.1 p.2) j
  simp_rw [htest, ← ENNReal.rpow_natCast]
  rw [show (fun p : Set Site × Site => (⨆ i, testedSum (gK i) p.1 p.2) ^ (n : ℝ)) =
      (fun p => ⨆ i, testedSum (gK i) p.1 p.2 ^ (n : ℝ)) by
    funext p
    exact (ENNReal.iSup_rpow_of_nonneg (Nat.cast_nonneg n)
      (fun i => testedSum (gK i) p.1 p.2))]
  rw [lintegral_iSup (fun i => (test_sum_measurable (gK i)).pow_const _) (fun i j hij p =>
    ENNReal.rpow_le_rpow (show testedSum (gK i) p.1 p.2 ≤ testedSum (gK j) p.1 p.2 from
      tsum_le_tsum fun v : p.1 => hmono hij (v.1 - p.2)) (Nat.cast_nonneg n))]
  exact iSup_le fun i => by simpa only [ENNReal.rpow_natCast] using hb (gK i) (hle i) (hsum i)

private theorem fourier_twoPoint_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Torus) :
    absFourier (twoPoint L β) k = chiReal L β * |phi L β k| := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have he : fourier (twoPoint L β) k = (chiReal L β : ℂ) * phiHat L β k := by
    rw [fourier, phiHat, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hχ.ne')]
  simp [absFourier, he, phiHat_eq_ofReal_phi, Real.norm_of_nonneg hχ.le]

private theorem norm_scaling {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {q : ℝ} (hq : 2 < q) {C : ℝ} (hC : 0 ≤ C)
    (g : Site → ℝ≥0∞) :
    ENNReal.ofReal C *
      (eLpNorm (absFourier (twoPoint L β)) (ENNReal.ofReal q) volume ^ 2 *
        eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / 2)) Measure.count) =
      ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
      eLpNorm (phi L β) (ENNReal.ofReal q) (nuMeasure L β) ^ 2 *
      scaledNorm L β (ENNReal.ofReal (q / 2)) (fun x => (g x).toReal) := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hsm : absFourier (twoPoint L β) = chiReal L β • fun k => ‖phi L β k‖ := by
    funext k
    exact fourier_twoPoint_eq hβ k
  have hp : Continuous (phi L β) := by
    unfold phi phiHat
    exact Complex.continuous_re.comp
      (continuous_tsum_smul_mFourier (by
        simp only [Complex.norm_real, Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β _)]
        exact summable_normalizedTwoPoint hβ))
  rw [hsm, eLpNorm_const_smul, eLpNorm_norm _ hp.aestronglyMeasurable,
    Real.eNorm_eq_ofReal hχ.le, eLpNorm_nuMeasure hξ, scaledNorm,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ q), ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)]
  have hcoef : ENNReal.ofReal C * ENNReal.ofReal (chiReal L β) ^ 2 =
      ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        ENNReal.ofReal (corrLength L β ^ (6 * q⁻¹)) ^ 2 *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - (q / 2)⁻¹))) := by
    rw [← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hξ.le _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (corrLength L β ^ (6 * q⁻¹)) 2, ← Real.rpow_mul hξ.le,
      mul_assoc, ← Real.rpow_add hξ]
    have he : 6 * q⁻¹ * (2 : ℕ) + 6 * (1 - (q / 2)⁻¹) = 6 := by
      have hq₀ : q ≠ 0 := by linarith
      field_simp
      ring
    rw [he, Real.rpow_ofNat, div_mul_cancel₀ _ (pow_ne_zero _ hξ.ne')]
  calc
    _ = (ENNReal.ofReal C * ENNReal.ofReal (chiReal L β) ^ 2) *
        eLpNorm (phi L β) (ENNReal.ofReal q) volume ^ 2 *
        eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / 2)) Measure.count := by ring
    _ = _ := by rw [hcoef]; ring

end Auxiliary342

set_option linter.unusedVariables false in
theorem rooted_test_tree_norm_of_inputs
    (h_rooted_moment_tree_bound : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ),
      ∫⁻ p, (∑' v : p.1, g ((v : Fin 6 → ℤ) - p.2)) ^ n ∂rootedLaw L β ≤
        (susceptibility L β)⁻¹ *
          ∑' (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), (∏ i, g (v i)) *
            ∑' H : ↥(binaryHierarchies (n + 1)),
              ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ //
                  ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i},
                ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim 0 zH.1))
    (h_fourier_tree_estimate : ∀ (ι : Type u) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₀' : q₀ ≤ 4)
      (E : UnitAddTorus (Fin 6) → ℝ) (hE : ∀ k, 0 ≤ E k) (hEm : AEStronglyMeasurable E volume)
      (F : ι → UnitAddTorus (Fin 6) → ℝ) (hF : ∀ i k, 0 ≤ F i k)
      (hFm : ∀ i, AEStronglyMeasurable (F i) volume),
      (∀ T : FreeMagma ι,
        eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
          eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
            FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume)
              T) ∧
      (∀ (x₁ : FreeMagma ι) (xs : List (FreeMagma ι)),
        ∫⁻ k, ENNReal.ofReal
            (xs.foldl
              (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
                volume)
              (fun k => E 0 * E k * branchTransform E F x₁ k) k) ≤
          ENNReal.ofReal (E 0) *
            ((x₁ :: xs).map fun x =>
              eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
                FreeMagma.lift
                  (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod))
    (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) := by
  classical
  let n := ⌈m⌉₊
  have hn : 0 < n := Nat.ceil_pos.2 (by linarith)
  let N := Fintype.card ↥(binaryHierarchies (n + 1))
  let C : ℝ := (N : ℝ) + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨C, by linarith, 1, ?_⟩
  intro L hL T _ β hβ htime _ g hg
  dsimp only
  have hβ₀ : 0 < (β : ℝ) := by
    by_contra! hb
    have he : β = 0 := NNReal.coe_eq_zero.1 (le_antisymm hb β.coe_nonneg)
    rw [he, NNReal.coe_zero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at htime
    have := one_le_entryR hL
    rw [entryS0] at htime
    nlinarith only [this, htime]
  have hξ := Auxiliary92.corrLength_pos hL hβ₀ hβ
  let χ := susceptibility L β
  let τ := twoPoint L β
  have hχ₀ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hτ : ∑' x, τ x ≠ ⊤ := (tsum_twoPoint L β).trans_ne hχt
  let E := Auxiliary342.absFourier τ
  let A (f : Auxiliary342.Site → ℝ≥0∞) := eLpNorm E (ENNReal.ofReal q₀) volume ^ 2 *
    eLpNorm (fun x => (f x).toReal) (ENNReal.ofReal (q₀ / 2)) Measure.count
  have hdiagram (f : Auxiliary342.Site → ℝ≥0∞) (hf : ∑' x, f x ≠ ⊤)
      (H : ↥(binaryHierarchies (n + 1))) :
      (∑' (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site), (∏ i, f (v i)) *
        ∑' z : {z : ↥H.1 → Auxiliary342.Site //
            ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Auxiliary342.Site) i},
          ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1)) ≤ χ * A f ^ n := by
    obtain ⟨t, ts, hlen, heq⟩ := Auxiliary342.exists_spine.{u} hn H τ f
    rw [heq]
    have hest := (h_fourier_tree_estimate PUnit.{u+1} q₀ hq₀ hq₄ E
      (fun _ => norm_nonneg _) (Auxiliary342.continuous_absFourier hτ).aestronglyMeasurable
      (fun _ => Auxiliary342.absFourier f) (fun _ _ => norm_nonneg _)
      (fun _ => (Auxiliary342.continuous_absFourier hf).aestronglyMeasurable)).2 t ts
    have hE₀ : ENNReal.ofReal (E 0) = χ :=
      (ofReal_norm _).trans ((Auxiliary342.fourier_zero hτ).trans (tsum_twoPoint L β))
    rw [hE₀] at hest
    refine ((Auxiliary342.spine_le_integral hτ (twoPoint_neg L β) hf t ts).trans hest).trans ?_
    simp only [Auxiliary342.lift_constant, ← mul_pow, Auxiliary342.attachment_product, hlen]
    apply mul_le_mul' le_rfl
    apply pow_le_pow_left'
    unfold A
    rw [pow_two, mul_assoc]
    exact mul_le_mul' le_rfl (Auxiliary342.test_fourier_holder hq₀ hq₄ hτ hf)
  have hmoment :
      ∫⁻ p, testedSum g p.1 p.2 ^ n ∂rootedLaw L β ≤ (ENNReal.ofReal C * A g) ^ n := by
    apply Auxiliary342.integral_test_pow_le n g hg
    intro f hfg hf
    have hAf : A f ≤ A g := by
      unfold A
      apply mul_le_mul' le_rfl
      apply eLpNorm_mono_ae_real .of_discrete
      exact Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
          ENNReal.toReal_mono (hg x).ne (hfg x)
    refine ((h_rooted_moment_tree_bound L β hβ f n).trans ?_)
    let d (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site) (H : ↥(binaryHierarchies (n + 1))) :=
      (∏ i, f (v i)) * ∑' z : {z : ↥H.1 → Auxiliary342.Site //
        ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Auxiliary342.Site) i},
        ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1)
    have hd (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site) : (∑' H, d x v H) =
        (∏ i, f (v i)) * ∑' H : ↥(binaryHierarchies (n + 1)),
          ∑' z : {z : ↥H.1 → Auxiliary342.Site //
            ∀ i, z ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Auxiliary342.Site) i},
            ∏ B : ↥H.1, τ (z.1 B - (TreeGraph.parOf H.1 B).elim 0 z.1) :=
      ENNReal.tsum_mul_left
    have hs :
        (∑' (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site) (H : ↥(binaryHierarchies (n + 1))), d x v H) =
          ∑' (H : ↥(binaryHierarchies (n + 1))) (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site), d x v H :=
      (tsum_congr fun _ => tsum_comm).trans tsum_comm
    calc
      _ = χ⁻¹ * (∑' (x : Auxiliary342.Site) (v : Fin n → Auxiliary342.Site)
          (H : ↥(binaryHierarchies (n + 1))), d x v H) :=
        congrArg (χ⁻¹ * ·) (tsum_congr fun x => tsum_congr fun v => (hd x v).symm)
      _ ≤ χ⁻¹ * (∑' _ : ↥(binaryHierarchies (n + 1)), χ * A f ^ n) := by
        rw [hs]
        exact mul_le_mul' le_rfl (tsum_le_tsum (hdiagram f hf))
      _ = (N : ℝ≥0∞) * A f ^ n := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change χ⁻¹ * ((N : ℝ≥0∞) * (χ * A f ^ n)) = _
        rw [show χ⁻¹ * ((N : ℝ≥0∞) * (χ * A f ^ n)) =
          (χ⁻¹ * χ) * ((N : ℝ≥0∞) * A f ^ n) by ring,
          ENNReal.inv_mul_cancel hχ₀ hχt, one_mul]
      _ ≤ (ENNReal.ofReal C * A g) ^ n := by
        rw [mul_pow (ENNReal.ofReal C)]
        have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hC
        have hN : (N : ℝ≥0∞) ≤ ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
        have hpow := pow_le_pow_right₀ h₁ (show 1 ≤ n from hn)
        rw [pow_one] at hpow
        exact mul_le_mul' (hN.trans hpow) (pow_le_pow_left' hAf _)
  let : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  have hNnorm : eLpNorm (fun p : Set Auxiliary342.Site × Auxiliary342.Site => testedSum g p.1 p.2)
      (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal C * A g := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hn').ne'
      ENNReal.ofReal_ne_top (Auxiliary342.test_sum_measurable g).aestronglyMeasurable,
      ENNReal.toReal_ofReal hn'.le]
    simp only [ENNReal.rpow_natCast, eNorm_eq_self, one_div]
    exact (ENNReal.rpow_le_rpow hmoment (inv_nonneg.2 hn'.le)).trans_eq
      (ENNReal.pow_rpow_inv_natCast hn.ne' _)
  have hnorm := (eLpNorm_le_eLpNorm_of_exponent_le (f := fun p : Set Auxiliary342.Site × Auxiliary342.Site =>
    testedSum g p.1 p.2) (ENNReal.ofReal_le_ofReal (Nat.le_ceil m))).trans hNnorm
  exact hnorm.trans_eq (Auxiliary342.norm_scaling hβ hξ hq₀ (by linarith) g)

end Z6
