module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.OddFirstCycleLargeRatesBoundaryAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-!
# Large-rate part of the long cycle boundary

Cut the contact from E to its successor, retaining the large-contact tests on all but at most
three edges in the resulting path.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1413
noncomputable section

open Auxiliary576 Auxiliary1033 Auxiliary164
open Auxiliary1024 (Wm Tup anchor)
variable {L k n : ℕ} {β : ℝ≥0} {γ t : ℝ}

abbrev cost (B d G : ℝ) (b : Bool) := B * (if b then d ^ (1/20 : ℝ) else G⁻¹)

theorem norm_cost (hh : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hd : 0 < flowLambda L β) {B : ℝ} (hB : 1 ≤ B) (u : ℝ≥0∞)
    (hs : hsValue L β u ≤ ENNReal.ofReal (B ^ 2 * flowLambda L β ^ (1/10 : ℝ))) :
    ∀ b, (∑' A, μ L β A * energy L β (ker L β u b A)) ≤
      ENNReal.ofReal (cost B (flowLambda L β) (flowG L β) b) ^ 2 := by
  rintro (_ | _)
  · refine (unrestricted hh hb hg u).trans (ENNReal.pow_le_pow_left ?_)
    simp only [cost, Bool.false_eq_true, ite_false, ← ENNReal.ofReal_inv_of_pos hg]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hB)
  · refine hs.trans_eq ?_
    simp only [cost, ite_true]
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_mul_natCast hd.le]
    norm_num

theorem cost_prod {B d G : ℝ} (hB : 1 ≤ B) (hd : 0 < d) (hd1 : d ≤ 1) (hg : 0 < G)
    (hg1 : G ≤ 1) (σ : Fin (n+1) ≃ Fin (2*k)) (E E' : Fin (2*k)) :
    (∏ i, cost B d G (flags σ E E' i)) ≤
      B ^ n * (G ^ (-3 : ℝ) * (d ^ (1/20 : ℝ)) ^ (n-3)) := by
  let s := exempt σ E E'
  have hs := exempt_le σ E E'
  have hcard : n - 3 ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left hs _
  have hG' : (G⁻¹) ^ s.card ≤ G ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hg.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_right₀ (one_le_inv₀ hg |>.mpr hg1) hs
  have hd' : (d ^ (1/20 : ℝ)) ^ (Finset.univ \ s).card ≤ (d ^ (1/20 : ℝ)) ^ (n-3) :=
    pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one hd.le hd1 (by norm_num)) hcard
  simp only [cost, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_mul_prod_compl s]
  refine le_trans (le_of_eq ?_) (mul_le_mul hG' hd' (by positivity) (by positivity))
  rw [← Finset.prod_const, ← Finset.prod_const]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [flags, show i ∈ exempt σ E E' from hi]
  · exact Finset.prod_congr rfl fun i hi => by
      simp [flags, show i ∉ exempt σ E E' from Finset.mem_compl.mp hi]

abbrev loss (L : ℕ) (β : ℝ≥0) (γ : ℝ) {m : ℕ} (a : Fin m → ℕ) :=
  flowG L β * chiReal L β * flowLambda L β ^ (-γ) *
    (zpowUnit L β a * flowLambda L β ^ (-6 * γ))

theorem tuple_cut (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (ht : 0 ≤ t)
    (a : Fin (2*k) → ℕ) (ha : (∑ i, a i) ≤ 3)
    (E E' : Fin (2*k)) (σ τ : Fin (n+1) ≃ Fin (2*k))
    (h₀ : σ (first n) = finRotate _ E) (h₁ : σ (Fin.last n) = E)
    (he : ∀ i, let w := σ (finRotate _ i)
      (τ i = σ i ∧ finRotate _ (τ i) = w) ∨
      (τ i = w ∧ finRotate _ (τ i) = σ i))
    (A : Fin (2*k) → Shape) (f : ℝ≥0∞) (hf : f ≤ 1) :
    let g := ContactGraph.cycle k
    Wm L g a A * (cutoffWeight L β g γ A * if large L g E E' t A then f else 0) ≤
      Wm L g a A * (cutoffWeight L β g γ A * badTest L β g γ A) +
      ENNReal.ofReal (loss L β γ a) * ((A (σ 0)).card *
        path L (ENNReal.ofReal t) (flags σ E E') (A ∘ σ)) := by
  intro g
  by_cases hh : large L g E E' t A
  swap
  · simp [hh]
  rw [ite_eq_left hh]
  by_cases h : badShape L β g γ A
  · have hbad : badTest L β g γ A = 1 := ite_eq_left h
    rw [hbad]
    exact le_add_right (mul_le_mul_right (mul_le_mul_right hf _) _)
  apply le_add_left
  by_cases hc : cutoffWeight L β g γ A = 0
  · simp [hc]
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by rwa [ENNReal.ofReal_coe_nnreal])
  have hr : mergeRate L (A E) (A (finRotate _ E)) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) :=
    le_of_not_gt fun h' => h (.inr (.inr ⟨E,h'⟩))
  have hm := mark_le hb hd hd1 hγ g a ha A hc h (finRotate _ E) E
  refine (mul_le_of_le_one_right' (mul_le_one' (cutoffWeight_le_one _ _ _ _ _) hf)).trans ?_
  change (∏ i : Fin (2*k), mergeRate L (A i) (A (finRotate _ i))) * _ ≤ _
  rw [cut_product E E' _ σ τ h₀ h₁ he ht A hh]
  refine (mul_le_mul' (mul_le_mul_left hr _) hm).trans_eq ?_
  change σ 0 = _ at h₀
  rw [loss, ENNReal.ofReal_mul (show 0 ≤ flowG L β * chiReal L β * flowLambda L β ^ (-γ) by positivity), h₀, path, Function.comp_apply, h₁]
  simp only [Function.comp_apply]
  ac_rfl

abbrev rawJo (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph)
    (r : Fin g.n) (a : Fin g.n → ℕ) (f : Tup g → ℝ≥0∞) :=
  exposureSum L β g r (joLaw g) (joEta g) a (withCutoff L β g a γ fun _ A _ _ => f A)

theorem raw_cut (hh : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (ht : 0 ≤ t)
    (a : Fin (2*k) → ℕ) (ha : (∑ i, a i) ≤ 3)
    (E E' r : Fin (2*k)) (f : (Fin (2*k) → Shape) → ℝ≥0∞) (hf : ∀ A, f A ≤ 1)
    (σ τ : Fin (n+1) ≃ Fin (2*k))
    (h₀ : σ (first n) = finRotate _ E) (h₁ : σ (Fin.last n) = E)
    (he : ∀ i, let w := σ (finRotate _ i)
      (τ i = σ i ∧ finRotate _ (τ i) = w) ∨
      (τ i = w ∧ finRotate _ (τ i) = σ i))
    {B : ℝ} (hB : 1 ≤ B)
    (hs : hsValue L β (ENNReal.ofReal t) ≤ ENNReal.ofReal (B ^ 2 * flowLambda L β ^ (1/10 : ℝ))) :
    let g := ContactGraph.cycle k
    let D b := ENNReal.ofReal (cost B (flowLambda L β) (flowG L β) b)
    rawJo L β γ g r a (fun A => if large L g E E' t A then f A else 0) ≤
      rawJo L β γ g r a (badTest L β g γ) +
      ENNReal.ofReal (loss L β γ a) * (susceptibility L β * (scale L β ^ n *
        ∏ i, D (flags σ E E' i))) := by
  intro g D
  have hp := jo_path hh hb hg (ENNReal.ofReal t) D (norm_cost hh hb hg hd hB _ hs)
    (flags σ E E') g σ
  rw [← reroot_path L β _ _ g σ r] at hp
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right hp _) _)
  unfold rawJo withCutoff
  rw [raw L β g r a (fun A => cutoffWeight L β g γ A * if large L g E E' t A then f A else 0),
    raw L β g r a (fun A => cutoffWeight L β g γ A * badTest L β g γ A)]
  unfold sumAt atomSum
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  have h := tuple_cut hb hg hd hd1 hγ ht a ha E E' σ τ h₀ h₁ he A _ (hf A)
  refine (mul_le_mul_right (mul_le_mul_right h _) _).trans_eq ?_
  rw [mul_add, mul_add]
  congr 1
  dsimp only
  ac_rfl

abbrev resultFactor (d G γ B : ℝ) (n : ℕ) :=
  d ^ (-1 - 7 * γ) * (B ^ n * (G ^ (-3 : ℝ) * (d ^ (1/20 : ℝ)) ^ (n-3)))

private theorem algebra (n : ℕ) (d G χ z γ x : ℝ) (hd : 0 < d) (hG : 0 < G)
    (hχ : 0 < χ) (hz : 0 < z) :
    G * χ * d ^ (-γ) * (z * d ^ (-6 * γ)) * (χ * ((G * χ) ^ n * x)) /
      (χ * (G * χ) ^ (n+1) * d * z) = d ^ (-1 - 7 * γ) * x := by
  have h : d ^ (-1 - 7 * γ) = d⁻¹ * (d ^ (-γ) * d ^ (-6 * γ)) := by
    rw [show -1 - 7 * γ = -1 + (-γ + -6 * γ) by ring, Real.rpow_add hd,
      Real.rpow_add hd, Real.rpow_neg_one]
  rw [h, pow_succ]
  field_simp

theorem large_mass (hh : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (ht : 0 ≤ t)
    (a : Fin (2*k) → ℕ) (ha : (∑ i, a i) ≤ 3)
    (E E' r : Fin (2*k)) (hE : (ContactGraph.cycle k).odd E = false)
    (f : (Fin (2*k) → Shape) → ℝ≥0∞) (hf : ∀ A, f A ≤ 1) (hn : n + 1 = 2*k)
    {B : ℝ} (hB : 1 ≤ B)
    (hs : hsValue L β (ENNReal.ofReal t) ≤ ENNReal.ofReal (B ^ 2 * flowLambda L β ^ (1/10 : ℝ))) :
    let g := ContactGraph.cycle k
    J L β γ g r a (fun A => if large L g E E' t A then f A else 0) ≤
      J L β γ g r a (badTest L β g γ) +
        resultFactor (flowLambda L β) (flowG L β) γ B n := by
  intro g
  obtain ⟨hg,hg1⟩ := scales hh hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by rwa [ENNReal.ofReal_coe_nnreal])
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le
    (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))
  have hz' : 0 < zpowUnit L β a := by unfold zpowUnit; positivity
  obtain ⟨σ, τ, h₀, h₁, _, he⟩ :=
    layout k n hn E (finRotate _ E) hE (Or.inl rfl)
  have hu : exposureUnit L β g a =
      chiReal L β * (flowG L β * chiReal L β) ^ (n+1) * flowLambda L β * zpowUnit L β a := by
    rw [hn]; rfl
  have hu' : 0 < exposureUnit L β g a := by rw [hu]; positivity
  let x := ∏ i, cost B (flowLambda L β) (flowG L β) (flags σ E E' i)
  let y := loss L β γ a * (chiReal L β * ((flowG L β * chiReal L β) ^ n * x))
  have hy : 0 ≤ y := by
    have hx : 0 ≤ x := Finset.prod_nonneg fun _ _ => by unfold cost; split <;> positivity
    dsimp only [y, loss]; positivity
  have hx : ENNReal.ofReal y = ENNReal.ofReal (loss L β γ a) *
      (susceptibility L β * (scale L β ^ n *
        ∏ i, ENNReal.ofReal (cost B (flowLambda L β) (flowG L β) (flags σ E E' i)))) := by
    dsimp only [y, x, scale]
    have hl : 0 ≤ loss L β γ a := by unfold loss; positivity
    rw [ENNReal.ofReal_mul hl, ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_mul (show 0 ≤ (flowG L β * chiReal L β) ^ n by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hg.le, χeq hb,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold cost; split <;> positivity)]
  have ht' : rawJo L β γ g r a (badTest L β g γ) ≠ ⊤ :=
    (jo_finite hb g (.inl ⟨k,rfl⟩) r a _ (fun _ A _ _ => mul_le_one'
      (cutoffWeight_le_one _ _ _ _ _) (by unfold badTest; split <;> simp))).ne
  have bound := raw_cut hh hb hg hd hd1 hγ ht a ha E E' r f hf σ τ h₀ h₁ he hB hs
  dsimp only at bound
  rw [← hx] at bound
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht', ENNReal.ofReal_ne_top⟩) bound
  rw [ENNReal.toReal_add ht' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy] at h
  refine (div_le_div_of_nonneg_right h hu'.le).trans ?_
  rw [add_div]
  apply add_le_add_right
  rw [hu]
  dsimp only [y, loss]
  rw [algebra n _ _ _ _ _ _ hd hg hχ hz']
  exact mul_le_mul_of_nonneg_left (cost_prod hB hd hd1 hg hg1 σ E E') (by positivity)

private theorem powers (d G c γ : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hg : 0 < G)
    (hg1 : G ≤ 1) (hc : 0 < c) (hcg : c * d ^ (0.287 : ℝ) ≤ G)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 1000) (m : ℕ) (hm : 86 ≤ m) :
    let v := d ^ (-1 - 7 * γ) * G ^ (-3 : ℝ) * (d ^ (1/20 : ℝ)) ^ m
    d ^ ((m:ℝ) + 4) ≤ v ∧ v ≤ c ^ (-3 : ℝ) * d := by
  intro v
  have hm' : 86 ≤ (m:ℝ) := by exact_mod_cast hm
  constructor
  · have h' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num : (-3:ℝ) ≤ 0)
    calc
      _ ≤ d ^ (-1 - 7 * γ + (1/20 : ℝ) * m) :=
        Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
      _ = d ^ (-1 - 7 * γ) * (d ^ (1/20 : ℝ)) ^ m := by
        rw [Real.rpow_add hd, Real.rpow_mul_natCast hd.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h') (by positivity)
  · calc
      v ≤ d ^ (-1 - 7 * γ) * (c * d ^ (0.287 : ℝ)) ^ (-3 : ℝ) * (d ^ (1/20 : ℝ)) ^ m := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hcg (by norm_num)) (by positivity))
          (by positivity)
      _ = c ^ (-3 : ℝ) * d ^ (-1 - 7 * γ + 0.287 * (-3) + (1/20 : ℝ) * m) := by
        rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hd.le,
          Real.rpow_add hd, Real.rpow_add hd, Real.rpow_mul_natCast hd.le]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd1
          (show (1:ℝ) ≤ -1 - 7 * γ + 0.287 * (-3) + (1/20 : ℝ) * m by linarith)

theorem combine {d G c γ Ct B x tail : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hg : 0 < G)
    (hg1 : G ≤ 1) (hc : 0 < c) (hcg : c * d ^ (0.287 : ℝ) ≤ G)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 1000) (hCt : 0 < Ct) (hB : 1 ≤ B)
    (hk : 90 ≤ 2 * k) (hn : n + 1 = 2*k)
    (ht : tail ≤ Ct * d ^ ((2:ℝ)*k)) (hx : x ≤ tail + resultFactor d G γ B n) :
    let C := Ct + B ^ n
    x ≤ C * d ^ (-1 - 7 * γ) * G ^ (-3 : ℝ) * (C * d ^ (1 / 20 : ℝ)) ^ (2 * k - 4) ∧
    x ≤ C * c ^ (-3 : ℝ) * d := by
  intro C
  have hC : 1 ≤ C := le_add_of_nonneg_of_le hCt.le (one_le_pow₀ hB)
  let m := 2*k - 4
  have hm : 86 ≤ m := by unfold m; omega
  have hm' : (m:ℝ) + 4 = 2*k := by exact_mod_cast (show m + 4 = 2*k by unfold m; omega)
  obtain ⟨h₁, h₂⟩ := powers d G c γ hd hd1 hg hg1 hc hcg hγ hγ' m hm
  rw [hm'] at h₁
  let v := d ^ (-1 - 7 * γ) * G ^ (-3 : ℝ) * (d ^ (1/20 : ℝ)) ^ m
  have h : x ≤ C * v := by
    refine (hx.trans (add_le_add_left
      (ht.trans (mul_le_mul_of_nonneg_left h₁ hCt.le)) _)).trans_eq ?_
    dsimp only [C, resultFactor, v]
    rw [show n - 3 = m by unfold m; omega]
    ring
  constructor
  · refine h.trans ?_
    rw [mul_pow C]
    have h' : (d ^ (1 / 20 : ℝ)) ^ m ≤ C ^ m * (d ^ (1 / 20 : ℝ)) ^ m :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
    rw [show C * v = C * d ^ (-1 - 7 * γ) * G ^ (-3 : ℝ) * (d ^ (1 / 20 : ℝ)) ^ m by
      unfold v; ring]
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  · exact (h.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq (mul_assoc ..).symm

end
end Auxiliary1413

end Z6
