module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Contact identity for the additive Fourier mark

The exterior cluster expansion of the contact operator and symmetry of connectivity off a finite
set identify its Fourier coefficients with the attachment sums.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary904

private theorem swap_off {A : Finset (Fin 6 → ℤ)} {ω : Bond → Bool} {x z : Fin 6 → ℤ}
    (h : x ∈ clusterOff A ω z) : z ∈ clusterOff A ω x :=
  ⟨Auxiliary49.not_mem_of_mem_cluster_closeAt h.1 h.2, (mem_cluster_comm _ _ _).mp h.2⟩

/-- Expand the merger rate at a fixed endpoint over all potential attachment sites.
Deleted roots contribute zero by the definition of the off-cluster. -/
private theorem endpoint_rate (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    (∫⁻ ω, mergeRate L A (clusterOff A ω z) ∂percolationMeasure L β) =
      ∑' x, ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x z := by
  classical
  let E (x : Fin 6 → ℤ) := {ω : Bond → Bool | z ∈ clusterOff A ω x}
  have hm (x) : MeasurableSet (E x) := Auxiliary47.measurable_clusterOff' A x (measurableSet_mem z)
  have hω (ω : Bond → Bool) : mergeRate L A (clusterOff A ω z) =
      ∑' x, (E x).indicator (fun _ => ENNReal.ofReal (attachWeight L A x)) ω := by
    rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (clusterOff A ω z)
      (fun x => ENNReal.ofReal (attachWeight L A x))]
    refine tsum_congr fun x => ?_
    have hx : x ∈ clusterOff A ω z ↔ ω ∈ E x := ⟨swap_off, swap_off⟩
    simp only [Set.indicator_apply, hx]
  simp_rw [hω]
  rw [lintegral_tsum fun x => (measurable_const.indicator (hm x)).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator_const (hm x) _

/-- Exchange the two lattice sums under the finite total mass bound. -/
private theorem sum_by_endpoint {ι : Type} (K : ι → ι → ℝ≥0∞)
    (hK : (∑' z, ∑' x, K z x) ≠ ⊤) (w : ι → ℂ) (hw : ∀ z, ‖w z‖ ≤ 1) :
    (∑' x, ∑' z, ((K z x).toReal : ℂ) * w z) =
      ∑' z, ((∑' x, K z x).toReal : ℂ) * w z := by
  have hprod : (∑' p : ι × ι, K p.1 p.2) ≠ ⊤ := by
    rw [tsum_prod]
    exact hK
  have hs : Summable (Function.uncurry (fun z x => ((K z x).toReal : ℂ) * w z)) := by
    refine (ENNReal.summable_toReal hprod).of_norm_bounded fun p => ?_
    rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hw p.1)
  rw [hs.tsum_comm]
  refine tsum_congr fun z => ?_
  have hf (x) : K z x ≠ ⊤ := (ENNReal.lt_top_of_tsum_ne_top hprod (z, x)).ne
  rw [ENNReal.tsum_toReal_eq hf, Complex.ofReal_tsum, ← tsum_mul_right]

/-- A bounded phase can be integrated termwise against a nonnegative random
sequence of finite expected total mass. -/
private theorem integral_weighted_series {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) (R : ι → Ω → ℝ≥0∞) (hm : ∀ z, Measurable (R z))
    (hR : (∑' z, ∫⁻ ω, R z ω ∂μ) ≠ ⊤) (w : ι → ℂ) (hw : ∀ z, ‖w z‖ ≤ 1) :
    (∫ ω, ∑' z, ((R z ω).toReal : ℂ) * w z ∂μ) =
      ∑' z, ((∫⁻ ω, R z ω ∂μ).toReal : ℂ) * w z := by
  have hm' (z) : AEStronglyMeasurable (fun ω => ((R z ω).toReal : ℂ) * w z) μ :=
    ((Complex.measurable_ofReal.comp (hm z).ennreal_toReal).mul_const _).aestronglyMeasurable
  have hb (z) (ω) : ‖((R z ω).toReal : ℂ) * w z‖ₑ ≤ R z ω := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right ENNReal.toReal_nonneg (hw z))).trans ENNReal.ofReal_toReal_le
  rw [integral_tsum hm' (ne_top_of_le_ne_top hR (tsum_le_tsum fun z => lintegral_mono (hb z)))]
  refine tsum_congr fun z => ?_
  have hf := (ENNReal.lt_top_of_tsum_ne_top hR z).ne
  rw [integral_mul_const, integral_complex_ofReal,
    integral_toReal (hm z).aemeasurable (ae_lt_top' (hm z).aemeasurable hf)]

end Auxiliary904

/-- Proof: Fubini over `clustersOff` and cluster conditioning; the box-to-lattice sums are summable
below criticality. -/
theorem mark_variance_contact_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let G := flowG L β
    let χ := chiReal L β
    ∀ A : Finset Site,
      s β A = ((G * χ * A.card : ℝ) : ℂ) * contactOperator L β (fourierMark θ) (A : Set Site) := by
  intro Site attach s G χ A
  by_cases hA : A = ∅
  · subst A
    simp [s, attach, attachWeight]
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hc : ((G * χ * A.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Auxiliary214.contactOperator_fourierMark_coe hL hβ θ A, mul_inv_cancel_left₀ hc]
  let μ := percolationMeasure L β
  let R (z : Site) (ω : Bond → Bool) := mergeRate L A (clusterOff A ω z)
  let K (z x : Site) := ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x z
  have hm : ∀ z, Measurable (R z) := Auxiliary214.measurable_ext L A
  have hR : (∑' z, ∫⁻ ω, R z ω ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun z => (hm z).aemeasurable]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
      (susceptibility_lt_top hβ).ne) (Auxiliary2966.exterior_rate_bound L hL β A)
  have hrow (z) : (∫⁻ ω, R z ω ∂μ) = ∑' x, K z x := Auxiliary904.endpoint_rate L β A z
  have hK : (∑' z, ∑' x, K z x) ≠ ⊤ := by
    simp_rw [← hrow]
    exact hR
  rw [Auxiliary904.integral_weighted_series μ R hm hR (fun z => mFourier z θ)
    (Auxiliary23.norm_mFourier_apply_le θ)]
  simp_rw [hrow]
  rw [← Auxiliary904.sum_by_endpoint K hK (fun z => mFourier z θ) (Auxiliary23.norm_mFourier_apply_le θ)]
  refine tsum_congr fun x => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [K, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (attachWeight_nonneg L A x), Complex.ofReal_mul, mul_assoc]

end Z6
