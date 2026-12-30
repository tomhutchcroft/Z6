module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.EntryInitialMarginsAndPathsAux
import all Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Intensity differentiation of the frequency Laplacian

We close a rooted path by its final contact and retain the phases at two arbitrary marked
positions. The summable majorants for paths control the mixed derivative on a two-sided
subcritical interval.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1060
open Auxiliary545 Auxiliary565 InnerProductSpace
open Auxiliary896 (Controls)

/-- Apply the real-part identity to both the original and the rotated series. -/
private theorem complex_mixed {F : ℝ → Space → ℂ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, Mixed F y)
    (hi : Mixed (fun y => Complex.I • F y) x) :
    ∃ D : Space → ℂ, ContDiff ℝ 2 D ∧
      (∀ k, HasDerivAt (fun y => F y k) (D k) x) ∧
      HasDerivAt (fun y => lap (F y)) (lap D) x := by
  obtain ⟨D, _, hD, hd, hre⟩ := hf.self_of_nhds
  obtain ⟨E, _, _, he, him⟩ := hi
  have hE : E = Complex.I • D := by
    funext k
    exact (he k).unique ((hd k).const_mul Complex.I)
  have rot (g : Space → ℂ) (hg : ContDiff ℝ 2 g) :
      (lap (Complex.I • g)).re = -(lap g).im := by
    rw [lap, laplacian_smul _ hg.contDiffAt, smul_eq_mul, Complex.I_mul_re]
  rw [hE, rot _ hD] at him
  have him' : HasDerivAt (fun y => (lap (F y)).im) (lap D).im x := by
    have h := him.neg
    rw [neg_neg] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hf] with y hy
    change (lap (F y)).im = -(lap (Complex.I • F y)).re
    rw [rot _ hy.choose_spec.1, neg_neg]
  refine ⟨D, hD, hd, ?_⟩
  simpa only [Pi.add_def, Complex.re_add_im] using
    hre.ofReal_comp.add (him'.ofReal_comp.mul_const Complex.I)

private theorem mixed_series {L : ℕ} {t : ℝ≥0} {a x : ℝ} {ι : Type}
    {f : ι → ℝ → ℝ} {r : ι → ℝ} {G : ι → Space → ℂ} {C : ℝ} {k : ℕ}
    (hL : 1 ≤ L) (ha : 0 < a) (hf : Regular L a t f r) (hc : 0 ≤ C)
    (hg : ∀ i y, f i y ≠ 0 → Controls (G i) (ENNReal.ofReal (C * r i ^ k)))
    (hx : x ∈ Ioo a (t : ℝ)) :
    ∃ D : Space → ℂ, ContDiff ℝ 2 D ∧
      (∀ z, HasDerivAt (fun y => total f G y z) (D z) x) ∧
      HasDerivAt (fun y => lap (total f G y)) (lap D) x := by
  apply complex_mixed
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (series_data hL ha hf hc hg hy).2
  let H (i : ι) (z : Space) := Complex.I * G i z
  have hh (i : ι) (y) (hy : f i y ≠ 0) :
      Controls (H i) (ENNReal.ofReal (C * r i ^ k)) := by
    simpa only [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul] using
      (hg i y hy).scale Complex.I
  have heq : (fun y => Complex.I • total f G y) = total f H := by
    funext y z
    simp only [total, H, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm ..
  rw [heq]
  exact (series_data hL ha hf hc hh hx).2

variable {L n : ℕ} {b : ℝ≥0}

/-- Final contact and Fourier factors, with the second mark at position i. -/
private noncomputable def closing (L : ℕ) (i : Fin (n+1)) (A : Tuple (n+1)) (k : Space) : ℂ :=
  (w L (last A) (A 0) : ℂ) * (V (-k) (A 0) * V k (A i))

private theorem cycle_bracket (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i : Fin (n+1)) (k : Space) :
    rootBracketComplex L b (F16.pathSum L (n+1) (fun A => closing L i A k)) =
      phasedCycleSum L b (n+1) i k := by
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  unfold F16.pathSum finLift
  simp only [dite_eq_left (hw 0)]
  rw [(hw 0).coe_toFinset]
  let S := {A : Tuple (n+1) // (fun j => (A j : Set Site)) ∈ cycleTuples (n+1) ω (cluster ω 0)}
  let e : S → cycleTuples (n+1) ω (cluster ω 0) := fun A => ⟨fun j => (A.1 j : Set Site), A.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (funext fun j =>
      Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) j)), ?_⟩
    rintro ⟨A,hA⟩
    have hf (j) : (A j).Finite := by
      obtain ⟨x,hx⟩ := hA.1 j
      rw [← hx]
      exact hw x
    choose X hX using fun j => (hf j).exists_finset_coe
    exact ⟨⟨X, by rw [funext hX]; exact hA⟩, Subtype.ext (funext hX)⟩
  congr 1
  rw [← (Equiv.ofBijective e he).tsum_eq]
  apply tsum_congr
  rintro ⟨A,hA⟩
  have hvol (X Y : Block) :
      (∑' x : (X : Set Site), ∑' y : (Y : Set Site), F16.latticePhase k (y.val - x.val)) =
        V (-k) X * V k Y := by
    simp only [phase_sub, tsum_mul_left, tsum_mul_right]
    exact congrArg₂ (· * ·) (Finset.tsum_subtype X (F16.latticePhase (-k)))
      (Finset.tsum_subtype Y (F16.latticePhase k))
  change (pathWeight L A).toReal • closing L i A k =
    ((cycleWeight L (fun j => (A j : Set Site))).toReal : ℂ) *
      ∑' x : (A 0 : Set Site), ∑' y : (A i : Set Site), F16.latticePhase k (y.val - x.val)
  rw [hvol, Complex.real_smul, closing, w, last, cycleWeight,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (n+1)))),
    pathWeight, Fin.rev_zero, finRotate_last, ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc]

private theorem cycle_mixed (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 0 < (b : ℝ)) (i : Fin (n+1)) :
    let F := fun y : ℝ => phasedCycleSum L y.toNNReal (n+1) i
    ∃ D : Space → ℂ, ContDiff ℝ 2 D ∧
      (∀ z, HasDerivAt (fun y => F y z) (D z) (b : ℝ)) ∧
      HasDerivAt (fun y => lap (F y)) (lap D) (b : ℝ) := by
  intro F
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨a,ha,hab⟩ := exists_between hb₀
  have hx : (b : ℝ) ∈ Ioo a (t : ℝ) := ⟨hab, by exact_mod_cast hbt⟩
  obtain ⟨r,hr,hfit⟩ := paths hL ha ht n
  
  have hg (A : Tuple (n+1)) (x) (h : mass L A x ≠ 0) :
      Controls (closing L i A) (ENNReal.ofReal ((1 + 24 * (L : ℝ)^2) * r A ^ 5)) := by
    refine ((waves (hr.big A x h) (hfit 0 A x h) (hfit i A x h)).scale
      (w L (last A) (A 0) : ℂ)).mono ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right ((wl hL _ _).trans (hfit (Fin.rev 0) A x h).1)
      (by positivity : 0 ≤ (1 + 24 * (L : ℝ)^2) * r A ^ 4)).trans_eq (by ring)
  have heq : F =ᶠ[𝓝 (b : ℝ)] total (mass L) (closing L i) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    funext k
    have hs := (series_data hL ha hr (by positivity) hg hy).1 k
    have hy' := subcrit (Real.toNNReal_le_iff_le_coe.mpr hy.2.le) ht
    rw [show F y k = _ from (cycle_bracket hy' i k).symm]
    exact (bracket (L := L) (b := y.toNNReal) (f := fun A => closing L i A k) hs).2.tsum_eq.symm
  obtain ⟨D,hD,hd,hl⟩ := mixed_series hL ha hr (by positivity) hg hx
  refine ⟨D,hD,fun z => (hd z).congr_of_eventuallyEq ?_,hl.congr_of_eventuallyEq ?_⟩
  · filter_upwards [heq] with y hy using congrFun hy z
  · filter_upwards [heq] with y hy using congrArg lap hy

private theorem denominators (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (r : ℕ) :
    DifferentiableAt ℝ (fun y : ℝ => cycleUnitU L y.toNNReal r) x ∧
    DifferentiableAt ℝ (fun y : ℝ => xiSqReal L (y.toNNReal : ℝ)) x := by
  have hχ := Auxiliary645.diff_chi hx hc
  have hG := Auxiliary645.differentiableAt_flowG hx hc
  have hV := Auxiliary645.differentiableAt_flowV hx hc
  have hS := Auxiliary645.differentiableAt_flowS hx hc
  have hlam : DifferentiableAt ℝ (flowLambda L) x :=
    ((hV.pow 2).div (hS.pow 3) (pow_ne_zero _ (flowS_pos hL hx hc).ne')).const_mul continuumC4
  have hξ : DifferentiableAt ℝ (xiSqReal L) x :=
    (Auxiliary645.diff_s2 hx hc).div hχ (chiReal_pos hc).ne'
  constructor
  · refine ((hχ.mul ((hG.mul hχ).pow r)).mul hlam).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [cycleUnitU, Real.coe_toNNReal (r := y) (le_of_lt hy), Pi.mul_apply, Pi.pow_apply]
  · refine hξ.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [Real.coe_toNNReal y (le_of_lt hy)]

end Auxiliary1060

/-- The intensity derivative of the phased cycle sum is twice continuously differentiable in the
frequency at zero, the frequency Laplacian at zero commutes with the intensity derivative, and the
denominator U_r xi^2 of the spatial coefficient is two-sided differentiable in the intensity. -/
theorem phased_cycle_laplacian_beta_of_inputs
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (i : Fin r) (hi : i ≠ 0) :
    let phase := fun (b : ℝ) => phasedCycleSum L b.toNNReal r i
    let dphase := fun w => derivWithin (fun b => phase b w) (Ici 0) (β : ℝ)
    ContDiffAt ℝ 2 dphase 0 ∧
    HasDerivAt (fun b => Laplacian.laplacian (phase b) 0)
      (Laplacian.laplacian dphase 0) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => cycleUnitU L b.toNNReal r) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => xiSqReal L (b.toNNReal : ℝ)) (β : ℝ) := by
  
  have _ := h_subcritical_uniform_integrability
  have _ := h_box_truncation
  have _ := hi
  have hx : 0 < (β : ℝ) := NNReal.coe_pos.mpr hpos
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  cases r with
  | zero => omega
  | succ n =>
    intro phase dphase
    obtain ⟨D,hD,hd,hl⟩ := Auxiliary1060.cycle_mixed hL hβ hx i
    have he : dphase = D := by
      funext k
      unfold dphase
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact (hd k).deriv
    rw [he]
    exact ⟨hD.contDiffAt, hl, Auxiliary1060.denominators hL hx hc (n+1)⟩

end Z6
