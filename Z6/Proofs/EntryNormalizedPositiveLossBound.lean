module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Foundations.TwoPoint
import Z6.Bridge.Critical
import Z6.Bridge.Law

/-!
# Normalizing the positive losses

The scalar and volume contractions control the first two numerators. For the spatial kernel we use
a squared triangle inequality twice, at the cost of an absolute factor.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary509

private abbrev Site := Fin 6 → ℤ
private abbrev Kernel := Site → ℝ≥0∞

private theorem conv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (-y + x) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, -y + x), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

private theorem conv_assoc (f g h : Kernel) :
    (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  funext x
  simp only [conv_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, neg_add_cancel_left, neg_add_rev, add_assoc, mul_assoc]

private theorem conv_swap (f g h : Kernel) :
    f ⋆ᵣ₊ (g ⋆ᵣ₊ h) = g ⋆ᵣ₊ (f ⋆ᵣ₊ h) := by
  rw [← conv_assoc, DiscreteConvolution.addRingConvolution_comm f g, conv_assoc]

private theorem conv_even {f g : Kernel} (hf : ∀ z, f (-z) = f z)
    (hg : ∀ z, g (-z) = g z) (z : Site) : (f ⋆ᵣ₊ g) (-z) = (f ⋆ᵣ₊ g) z := by
  rw [conv_eq_tsum, conv_eq_tsum, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  change f (-y) * g (- -y + -z) = _
  rw [hf, ← neg_add, hg]

private theorem conv_zero (f g : Kernel) (hg : ∀ z, g (-z) = g z) :
    ∑' z, f z * g z = (f ⋆ᵣ₊ g) 0 := by
  simp only [conv_eq_tsum, add_zero, hg]

private theorem conv_mass (f g : Kernel) :
    ∑' z, (f ⋆ᵣ₊ g) z = (∑' z, f z) * ∑' z, g z := by
  simp only [conv_eq_tsum]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (f y * ·) ((Equiv.addLeft (-y)).tsum_eq g)

private theorem conv_cap (f g : Kernel) (A : ℝ≥0∞) (hg : (⨆ z, g z) ≤ A) (x : Site) :
    (f ⋆ᵣ₊ g) x ≤ (∑' z, f z) * A := by
  rw [conv_eq_tsum, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun y =>
    mul_le_mul_right ((le_iSup g (-y + x)).trans hg) _

private theorem interaction_mass {L : ℕ} (hL : 1 ≤ L) :
    ∑' z, ENNReal.ofReal (interaction L z) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
    Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

/-- Both diagrams needed for the scalar and volume terms follow from the uniform bound. -/
private theorem diagram_bounds (J τ : Kernel) (A : ℝ≥0∞)
    (hJ : ∑' z, J z = 1)
    (hK : (⨆ z, (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z) ≤ A) :
    ((J ⋆ᵣ₊ J) ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) 0 ≤ A ∧
    ((J ⋆ᵣ₊ J) ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)))) 0 ≤ (∑' z, τ z) * A := by
  let T := τ ⋆ᵣ₊ τ
  let K := J ⋆ᵣ₊ (T ⋆ᵣ₊ T)
  have hcap (x) : (J ⋆ᵣ₊ K) x ≤ A := by
    simpa only [hJ, one_mul] using conv_cap J K A hK x
  constructor
  · rw [conv_assoc]
    exact hcap 0
  · rw [conv_swap (τ ⋆ᵣ₊ τ) τ, conv_swap (J ⋆ᵣ₊ J) τ, conv_assoc J J]
    exact conv_cap τ (J ⋆ᵣ₊ K) A (iSup_le hcap) 0

private noncomputable def weight (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)

private noncomputable def moment (f : Kernel) : ℝ≥0∞ :=
  ∑' z, weight z * f z

/-- Each of the two loop types has the same total mass, by evenness. -/
private theorem bracket_mass (J τ : Kernel) (hJ : ∀ z, J (-z) = J z)
    (hτ : ∀ z, τ (-z) = τ z) :
    let T := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ T
    let H := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ ⋆ᵣ₊ T)
    (∑' z, (K z ^ 2 + 2 * τ z * H z)) = 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (T ⋆ᵣ₊ T)) 0 := by
  intro T K H
  have heK : ∀ z, K (-z) = K z := conv_even hJ (conv_even hτ hτ)
  have heH : ∀ z, H (-z) = H z :=
    conv_even (conv_even hJ hJ) (conv_even hτ (conv_even hτ hτ))
  have h1 : K ⋆ᵣ₊ K = (J ⋆ᵣ₊ J) ⋆ᵣ₊ (T ⋆ᵣ₊ T) := by
    unfold K
    rw [conv_assoc, conv_swap T J, ← conv_assoc J J]
  have h2 : τ ⋆ᵣ₊ H = (J ⋆ᵣ₊ J) ⋆ᵣ₊ (T ⋆ᵣ₊ T) := by
    unfold H
    rw [conv_swap τ (J ⋆ᵣ₊ J), ← conv_assoc τ τ]
  simp only [sq, mul_assoc, tsum_add, ENNReal.tsum_mul_left, conv_zero K K heK,
    conv_zero τ H heH, h1, h2]
  ring

private theorem bracket_moment (K τ H : Kernel) (A : ℝ≥0∞)
    (hK : (∑' z, weight z * K z ^ 2) ≤ A)
    (hτ : (∑' z, weight z * τ z * H z) ≤ A) :
    moment (fun z => K z ^ 2 + 2 * τ z * H z) ≤ 3 * A := by
  have he (z) : weight z * (K z ^ 2 + 2 * τ z * H z) =
      weight z * K z ^ 2 + 2 * (weight z * τ z * H z) := by ring
  simp only [moment, he, tsum_add, ENNReal.tsum_mul_left]
  exact (add_le_add hK (mul_le_mul_right hτ 2)).trans_eq (by ring)

private theorem norm_sq_eq (z : Site) : ‖latticeEuclid z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem weight_add (x y : Site) : weight (x + y) ≤ 2 * (weight x + weight y) := by
  have h : ‖latticeEuclid (x + y)‖ ^ 2 ≤
      2 * (‖latticeEuclid x‖ ^ 2 + ‖latticeEuclid y‖ ^ 2) := by
    simp only [norm_sq_eq, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg ((x i : ℝ) - y i)]
  simpa only [weight, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal h

private theorem conv_moment (f g : Kernel) :
    moment (f ⋆ᵣ₊ g) ≤ 2 * (moment f * (∑' z, g z) + (∑' z, f z) * moment g) := by
  let F := fun z => weight z * f z
  let G := fun z => weight z * g z
  calc
    _ ≤ ∑' z, 2 * ((F ⋆ᵣ₊ g) z + (f ⋆ᵣ₊ G) z) := by
      unfold moment
      refine tsum_le_tsum fun z => ?_
      simp only [conv_eq_tsum, ← tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      have h : weight z ≤ 2 * (weight y + weight (-y + z)) := by
        simpa using weight_add y (-y + z)
      exact (mul_le_mul_left h _).trans_eq (by dsimp only [F, G]; ring)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, tsum_add, conv_mass, conv_mass]
      rfl

private theorem twoPoint_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    moment (twoPoint L β) = ENNReal.ofReal (xiSqReal L β * chiReal L β) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [xiSqReal, Real.toNNReal_coe, div_mul_cancel₀ _ hχ.ne',
    ENNReal.ofReal_toReal (spatialSecondMoment_lt_top hβ).ne]
  have hsum (ω : Bond → Bool) :
      (∑' z : cluster ω 0, weight z) =
        ∑' z : Site, {η : Bond → Bool | z ∈ cluster η 0}.indicator (fun _ => weight z) ω := by
    rw [tsum_subtype]
    rfl
  symm
  simp only [spatialSecondMoment, ← norm_sq_eq]
  change (∫⁻ ω, ∑' z : cluster ω 0, weight z ∂percolationMeasure L β) = _
  simp_rw [hsum]
  rw [lintegral_tsum fun z =>
    (measurable_const.indicator (measurableSet_mem_cluster z)).aemeasurable]
  exact tsum_congr fun z => lintegral_indicator_const (measurableSet_mem_cluster z) _

private theorem upper_moment {τ F : Kernel} {χ ξ A B : ℝ}
    (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hτ : ∑' z, τ z = ENNReal.ofReal χ)
    (hm : moment τ = ENNReal.ofReal (ξ * χ))
    (hmass : (∑' z, F z) ≤ 3 * ENNReal.ofReal A)
    (hloop : moment F ≤ 3 * ENNReal.ofReal B) :
    moment ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ F) ≤ ENNReal.ofReal (24 * ξ * χ ^ 2 * A + 6 * χ ^ 2 * B) := by
  have hT := conv_moment τ τ
  rw [hm, hτ, ENNReal.ofReal_mul hξ] at hT
  refine (conv_moment (τ ⋆ᵣ₊ τ) F).trans ?_
  rw [conv_mass, hτ]
  refine (mul_le_mul_right (add_le_add (mul_le_mul' hT hmass) (mul_le_mul_right hloop _)) 2).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hχ]
  simp only [ENNReal.ofReal_ofNat]
  ring

private theorem spatial_sum {R : Site → ℝ} {U : Kernel} {M : ℝ}
    (hR : ∀ z, 0 ≤ R z ∧ R z ≤ (U z).toReal)
    (hM : 0 ≤ M) (hu : moment U ≤ ENNReal.ofReal M) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * R z) ∧
      (∑' z, ‖latticeEuclid z‖ ^ 2 * R z) ≤ M := by
  have ht : (∑' z, weight z * U z) < ⊤ := hu.trans_lt ENNReal.ofReal_lt_top
  have hs := ENNReal.summable_toReal ht.ne
  have hle (z) : ‖latticeEuclid z‖ ^ 2 * R z ≤ (weight z * U z).toReal := by
    rw [weight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hR z).2 (sq_nonneg _)
  have h := Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (hR z).1) hle hs
  refine ⟨h, (h.tsum_le_tsum hle hs).trans ?_⟩
  rw [← ENNReal.tsum_toReal_eq (fun z => ((le_tsum (fun y => weight y * U y) z).trans_lt ht).ne)]
  exact ENNReal.toReal_le_of_le_ofReal hM hu

private theorem scalar_volume_real {X D E : ℝ≥0∞} {χ A : ℝ}
    (hχ : 0 ≤ χ) (hA : 0 ≤ A) (hX : X = ENNReal.ofReal χ)
    (hD : D ≤ ENNReal.ofReal A) (hE : E ≤ X * ENNReal.ofReal A) :
    (3 * X ^ 2 * D).toReal ≤ 3 * χ ^ 2 * A ∧
    (9 * X ^ 4 * D + 24 * X ^ 3 * E).toReal ≤ 9 * χ ^ 4 * A + 24 * χ ^ 3 * (χ * A) := by
  subst X
  constructor
  · apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hχ, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hD _
  · apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hχ, ENNReal.ofReal_pow hχ, ENNReal.ofReal_pow hχ]
    simp only [ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul_right hD _) (mul_le_mul_right hE _)

/-- Divide the three estimates by the corresponding normalizations. -/
private theorem normalize {c C j q χ ξ G ζ s v r : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hj : 0 < j) (hq : 0 < q) (hχ : 0 < χ)
    (hg : c ≤ G) (hz : c * χ ^ 2 ≤ ζ) (hx : c * q * χ ≤ ξ)
    (hs : s ≤ 3 * χ ^ 2 * (C * j * χ))
    (hv : v ≤ 9 * χ ^ 4 * (C * j * χ) + 24 * χ ^ 3 * (χ * (C * j * χ)))
    (hr : r ≤ 24 * ξ * χ ^ 2 * (C * j * χ) + 6 * χ ^ 2 * (C * j * q * χ ^ 2)) :
    s / (G ^ 2 * χ ^ 3) + v / (G ^ 2 * χ ^ 3 * ζ) + r / (G ^ 2 * χ ^ 3 * ξ) ≤
      (27 * C / c ^ 2 + 39 * C / c ^ 3) * j := by
  have hG := hc.trans_le hg
  have hζ : 0 < ζ := lt_of_lt_of_le (by positivity) hz
  have hξ : 0 < ξ := lt_of_lt_of_le (by positivity) hx
  have hs' : s / (G ^ 2 * χ ^ 3) ≤ 3 * C / c ^ 2 * j := by
    rw [div_le_iff₀ (by positivity)]
    refine hs.trans ?_
    calc
      _ = 3 * C / c ^ 2 * j * (c ^ 2 * χ ^ 3) := by field_simp
      _ ≤ _ := by gcongr
  have hv' : v / (G ^ 2 * χ ^ 3 * ζ) ≤ 33 * C / c ^ 3 * j := by
    rw [div_le_iff₀ (by positivity)]
    refine hv.trans ?_
    calc
      _ = 33 * C / c ^ 3 * j * (c ^ 2 * χ ^ 3 * (c * χ ^ 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hr' : r / (G ^ 2 * χ ^ 3 * ξ) ≤ (24 * C / c ^ 2 + 6 * C / c ^ 3) * j := by
    rw [div_le_iff₀ (by positivity)]
    refine hr.trans ?_
    calc
      _ = 24 * C / c ^ 2 * j * (c ^ 2 * χ ^ 3 * ξ) +
          6 * C / c ^ 3 * j * (c ^ 2 * χ ^ 3 * (c * q * χ)) := by field_simp
      _ ≤ 24 * C / c ^ 2 * j * (G ^ 2 * χ ^ 3 * ξ) +
          6 * C / c ^ 3 * j * (G ^ 2 * χ ^ 3 * ξ) := by gcongr
      _ = _ := by ring
  exact (add_le_add (add_le_add hs' hv') hr').trans_eq (by ring)

end Auxiliary509

open Auxiliary509 in
theorem entry_normalized_positive_loss_bound_of_inputs
    (h_entry_scalar_volume_loss_tree_contractions : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let J2 := J ⋆ᵣ₊ J
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let χ := susceptibility L β
      let h := volumeMarkedTwoPoint L β
      let h₂ := volumeSquaredMarkedTwoPoint L β
      let hτ := h ⋆ᵣ₊ τ
      let qBound := (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => χ * hτ z))) 0
      let q₂Bound := (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ (fun z => χ * hτ z))) 0 +
        (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => 2 * χ * (h ⋆ᵣ₊ h) z + volumeMoment L β 2 * hτ z))) 0
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      qBound < ⊤ ∧ q₂Bound < ⊤ ∧ interactionSquareDiagram L β < ⊤ ∧
      (J2 ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      lossP L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h)) 0 ∧ lossP2 L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h₂)) 0 ∧
      lossQ L β ≤ qBound.toReal ∧ q₂ ≤ q₂Bound.toReal ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal)
    (h_entry_spatial_loss_kernel_bound : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      0 < ξ2 ∧ Summable wR ∧
      scalarLoss / (G ^ 2 * χ ^ 3) +
        volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
        (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L := by
  refine ⟨27 * C₀ / c₀ ^ 2 + 39 * C₀ / c₀ ^ 3, by positivity, ?_⟩
  intro L hL β hβ J τ τ2 τ3 K2 K4 χ G ξ2 D₂ q₂ scalarLoss volumeLoss wR
    hG hV hξ _hξ' hK4 h22 h13
  -- The first input supplies integrability as well as the two contracted estimates.
  obtain ⟨hp, hp2, hi, hi2, _, _, _, _, _, _, _, _, hs, hv⟩ :=
    h_entry_scalar_volume_loss_tree_contractions L β hβ
  have hj := entryJ_pos hL
  have hq : 0 < entryQJ L := by
    rw [entryQJ_eq]
    positivity
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hx : 0 < ξ2 := lt_of_lt_of_le (by positivity) hξ
  refine ⟨hp, hp2, hi, hi2, hx, ?_⟩
  have hX : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = (susceptibility L β).toReal by simp only [χ, chiReal, Real.toNNReal_coe],
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  let A := C₀ * entryJ L * χ
  let B := C₀ * entryJ L * entryQJ L * χ ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨hD, hE⟩ := diagram_bounds J τ (ENNReal.ofReal A) (interaction_mass hL) hK4
  have ht : ∑' z, τ z = susceptibility L β := tsum_twoPoint L β
  rw [ht] at hE
  obtain ⟨hs', hv'⟩ := scalar_volume_real hχ.le hA.le hX hD hE
  let H := (J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3
  let F := fun z => K2 z ^ 2 + 2 * τ z * H z
  have heJ (z) : J (-z) = J z := by simp only [J, Bridge.interaction_neg]
  have hmass : (∑' z, F z) ≤ 3 * ENNReal.ofReal A :=
    (bracket_mass J τ heJ (twoPoint_neg L β)).trans_le (mul_le_mul_right hD 3)
  have hloop : moment F ≤ 3 * ENNReal.ofReal B :=
    bracket_moment K2 τ H (ENNReal.ofReal B) h22 h13
  have hu := upper_moment hχ.le hx.le hA.le hB.le (ht.trans hX)
    (twoPoint_moment hβ) hmass hloop
  -- The second input gives pointwise domination by the outer convolution.
  have hr (z) : 0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ ((τ2 ⋆ᵣ₊ F) z).toReal :=
    (h_entry_spatial_loss_kernel_bound L β hβ z).2.2
  obtain ⟨hsum, hr'⟩ := spatial_sum hr (by positivity) hu
  exact ⟨hsum, Auxiliary509.normalize hc₀ hC₀ hj hq hχ hG ((le_div_iff₀ (pow_pos hχ 2)).mp hV)
    hξ (hs.trans hs') (hv.trans hv') hr'⟩

end Z6
