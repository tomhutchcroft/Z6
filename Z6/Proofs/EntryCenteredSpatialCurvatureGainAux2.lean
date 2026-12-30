module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.EntryCenteredSpatialCurvatureGainAux
import Z6.Bridge.Law
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# The square kernel of the contact operator

For the two-contact operator `T_k` and the Fourier mark `X_k`, `Ê|T_k X_k|²` is the transform of a
nonnegative lattice kernel `κ`. The kernel is dominated pointwise by `G⁻² μ * (J * μ) * (J * μ)`:
each attachment coefficient is at most `∑_(a ∈ A) (J * τ)(y - a)`, and the mass transport over the
root of the cluster turns the pair sum over the cluster into one more factor `μ`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary601

/-- `P(K_0 = A)`. -/
noncomputable def rootProb (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}

noncomputable def rootWeight (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  rootProb L b A * A.card / susceptibility L b

/-- The expected exterior merger rate at a site. -/
noncomputable def extCoef (L : ℕ) (b : ℝ≥0) (A : Finset Site) (y : Site) : ℝ≥0∞ :=
  ∫⁻ ω, mergeRate L (A : Set Site) (clusterOff A ω y) ∂percolationMeasure L b

/-- The normalization `(G χ |A|)⁻¹` of the contact operator. -/
noncomputable def scale (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ :=
  (flowG L b * chiReal L b * A.card)⁻¹

/-- The attachment coefficients of `T_k X_k` at a finite cluster. -/
noncomputable def attW (L : ℕ) (b : ℝ≥0) (A : Finset Site) (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (scale L b A) * extCoef L b A z

/-- The weights of the square `Ê|T_k X_k|²`. -/
noncomputable def sqW (L : ℕ) (b : ℝ≥0) (p : Finset Site × (Site × Site)) : ℝ≥0∞ :=
  rootWeight L b p.1 * (attW L b p.1 p.2.1 * attW L b p.1 p.2.2)

/-- The square kernel `κ(u) = ∑_(A, z) w_A a_A(z) a_A(z - u)`. -/
noncomputable def kappa (L : ℕ) (b : ℝ≥0) (u : Site) : ℝ≥0∞ :=
  ∑' i : Finset Site × Site, sqW L b (i.1, (i.2, i.2 - u))

private theorem chi_eq {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L b = ENNReal.ofReal (chiReal L b) := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

theorem volumeBiased_atoms {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) :
    volumeBiased L b f = ∑' A, rootWeight L b A * f A := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hb (fun C => (C.encard : ℝ≥0∞) * f C),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [rootWeight, rootProb, div_eq_mul_inv, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]
  ac_rfl

theorem rootWeight_mass {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : (∑' A, rootWeight L b A) = 1 := by
  simpa only [mul_one] using ((volumeBiased_atoms hb (fun _ => 1)).symm.trans (by
    rw [volumeBiased]
    simp only [mul_one]
    change susceptibility L b / susceptibility L b = 1
    exact ENNReal.div_self (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L b)))
      (susceptibility_lt_top hb).ne))

theorem tsum_extCoef_le {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0) (A : Finset Site) :
    ∑' y, extCoef L b A y ≤ A.card * susceptibility L b := by
  have h : ∑' y, extCoef L b A y =
      ∫⁻ ω, ∑' x : Site, mergeRate L (A : Set Site) (clusterOff A ω x) ∂percolationMeasure L b :=
    (lintegral_tsum fun x => (Auxiliary214.measurable_ext L A x).aemeasurable).symm
  rw [h]
  exact Auxiliary2966.exterior_rate_bound L hL b A

theorem tsum_extCoef_ne_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) : ∑' y, extCoef L b A y ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (susceptibility_lt_top hb).ne) (tsum_extCoef_le hL b A)

theorem scale_nonneg {L : ℕ} {b : ℝ≥0} (hG : 0 ≤ flowG L b) (A : Finset Site) :
    0 ≤ scale L b A := by
  unfold scale
  have : 0 ≤ chiReal L b := by rw [chiReal_coe]; exact ENNReal.toReal_nonneg
  positivity

theorem attW_mass_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (A : Finset Site) :
    ∑' z, attW L b A z ≤ ENNReal.ofReal (flowG L b)⁻¹ := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  unfold attW
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (tsum_extCoef_le hL b A) _).trans ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [scale]
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [chi_eq hb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le,
    ← ENNReal.ofReal_mul (scale_nonneg hG.le A)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold scale
  field_simp

private theorem integral_ext_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ∫ ω, ∑' x, ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ
        ∂percolationMeasure L b =
      ∑' x, ((extCoef L b A x).toReal : ℂ) * mFourier x θ := by
  have hmeas : ∀ x, AEStronglyMeasurable (fun ω : Bond → Bool =>
      ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ)
      (percolationMeasure L b) := fun x =>
    ((Complex.measurable_ofReal.comp (Auxiliary214.measurable_ext L A x).ennreal_toReal).mul_const
      _).aestronglyMeasurable
  have hle : ∀ x, ∫⁻ ω, ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) *
      mFourier x θ‖ₑ ∂percolationMeasure L b ≤ extCoef L b A x := by
    intro x
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul]
    calc ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ)‖ₑ * ‖mFourier x θ‖ₑ
        ≤ ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ)‖ₑ * 1 := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ _)
      _ = mergeRate L (A : Set Site) (clusterOff A ω x) := by
          rw [mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A _).ne]
  have hfin : ∑' x, ∫⁻ ω, ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) *
      mFourier x θ‖ₑ ∂percolationMeasure L b ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_extCoef_ne_top hL hb A) (tsum_le_tsum hle)
  rw [integral_tsum hmeas hfin]
  refine tsum_congr fun x => ?_
  rw [integral_mul_const, integral_complex_ofReal,
    integral_toReal (Auxiliary214.measurable_ext L A x).aemeasurable
      (ae_of_all _ fun _ => Auxiliary57.mergeRate_lt_top L A _)]
  rfl

theorem contact_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 ≤ flowG L b)
    (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L b (fourierMark θ) A = ∑' z, (attW L b A z).toReal • mFourier z θ := by
  rw [Auxiliary214.contactOperator_fourierMark_coe hL hb θ A, integral_ext_series hL hb θ A,
    ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [attW, ENNReal.toReal_mul, ENNReal.toReal_ofReal (scale_nonneg hG A), Complex.real_smul,
    scale]
  push_cast
  ring

private theorem fourier_abs_summable {ι : Type*} {h : ι → ℝ≥0∞}
    (hh : (∑' i, h i) ≠ ⊤) (z : ι → Site) (θ : UnitAddTorus (Fin 6)) :
    Summable fun i => ‖(h i).toReal • mFourier (z i) θ‖ := by
  refine (ENNReal.summable_toReal hh).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)

private theorem row_square_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (A : Finset Site) (θ : UnitAddTorus (Fin 6)) :
    ∑' p : Site × Site, ((attW L b A p.1 * attW L b A p.2).toReal) •
      mFourier (p.1 - p.2) θ = (‖contactOperator L b (fourierMark θ) A‖ ^ 2 : ℝ) := by
  let f (z : Site) : ℂ := (attW L b A z).toReal • mFourier z θ
  have hf : Summable fun z => ‖f z‖ :=
    fourier_abs_summable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (attW_mass_le hL hb hG A)) id θ
  have hfc : Summable fun z => ‖conj (f z)‖ := by simpa using hf
  calc
    _ = ∑' p : Site × Site, f p.1 * conj (f p.2) := by
      refine tsum_congr fun p => ?_
      simp only [f, Complex.real_smul, map_mul, Complex.conj_ofReal,
        ENNReal.toReal_mul, Complex.ofReal_mul, sub_eq_add_neg, mFourier_add, mFourier_neg]
      ring
    _ = (∑' z, f z) * conj (∑' z, f z) := by
      rw [RCLike.conj_tsum, tsum_mul_tsum_of_summable_norm hf hfc]
    _ = _ := by
      dsimp only [f]
      rw [← contact_series hL hb hG.le θ A, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sqW_mass_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) :
    (∑' p, sqW L b p) ≤ ENNReal.ofReal (flowG L b)⁻¹ ^ 2 := by
  let g := ENNReal.ofReal (flowG L b)⁻¹
  have hrow (A : Finset Site) :
      (∑' p : Site × Site, sqW L b (A, p)) = rootWeight L b A * (∑' z, attW L b A z) ^ 2 := by
    rw [tsum_prod', pow_two, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    rfl
  rw [tsum_prod']
  simp_rw [hrow]
  calc
    _ ≤ ∑' A, rootWeight L b A * g ^ 2 :=
      tsum_le_tsum fun A => mul_le_mul_right (pow_le_pow_left₀ (by positivity) (attW_mass_le hL hb hG A) 2) _
    _ = _ := by rw [ENNReal.tsum_mul_right, rootWeight_mass hb, one_mul]

theorem square_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (θ : UnitAddTorus (Fin 6)) :
    (((volumeBiased L b fun K =>
      (‖contactOperator L b (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal : ℝ) : ℂ) =
      ∑' p, (sqW L b p).toReal • mFourier (p.2.1 - p.2.2) θ := by
  have hfin := ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (sqW_mass_le hL hb hG)
  rw [volumeBiased_atoms hb, (fourier_abs_summable hfin (fun p => p.2.1-p.2.2) θ).of_norm.tsum_prod]
  have hc (A : Finset Site) : rootWeight L b A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (rootWeight L b) A).trans_eq (rootWeight_mass hb))
  rw [ENNReal.tsum_toReal_eq fun A => ENNReal.mul_ne_top (hc A) (by simp), Complex.ofReal_tsum]
  refine tsum_congr fun A => ?_
  have he (p : Site × Site) : (sqW L b (A,p)).toReal • mFourier (p.1-p.2) θ =
      ((rootWeight L b A).toReal : ℂ) *
        ((attW L b A p.1 * attW L b A p.2).toReal • mFourier (p.1-p.2) θ) := by
    rw [sqW, ENNReal.toReal_mul, mul_smul, Complex.real_smul]
  simp_rw [he, tsum_mul_left, row_square_series hL hb hG A]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- Grouping by the displacement `u = z - z'`. -/
private def shift : Finset Site × (Site × Site) ≃ Site × (Finset Site × Site) where
  toFun p := (p.2.1 - p.2.2, (p.1, p.2.1))
  invFun q := (q.2.1, (q.2.2, q.2.2 - q.1))
  left_inv p := by simp
  right_inv q := by simp

theorem kappa_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (θ : UnitAddTorus (Fin 6)) :
    (∑' u, kappa L b u) ≠ ⊤ ∧
    ∑' p, (sqW L b p).toReal • mFourier (p.2.1 - p.2.2) θ =
      ∑' u, (kappa L b u).toReal • mFourier u θ := by
  have hfin := ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (sqW_mass_le hL hb hG)
  let q : Site × (Finset Site × Site) → ℝ≥0∞ := fun x => sqW L b (shift.symm x)
  have hq : ∑' x, q x = ∑' p, sqW L b p := shift.symm.tsum_eq (sqW L b)
  have hk : ∑' u, kappa L b u = ∑' x, q x := by
    rw [tsum_prod']
    rfl
  refine ⟨by rw [hk, hq]; exact hfin, ?_⟩
  have hqfin : ∑' x, q x ≠ ⊤ := by rw [hq]; exact hfin
  have hS := (fourier_abs_summable hqfin (fun x => x.1) θ).of_norm
  rw [← shift.symm.tsum_eq, show (fun x => (sqW L b (shift.symm x)).toReal •
      mFourier ((shift.symm x).2.1 - (shift.symm x).2.2) θ) =
      fun x => (q x).toReal • mFourier x.1 θ from funext fun x => by simp [q, shift],
    hS.tsum_prod]
  refine tsum_congr fun u => ?_
  change ∑' c, (q (u, c)).toReal • mFourier u θ = _
  have hu : ∑' i, q (u, i) ≠ ⊤ :=
    ne_top_of_le_ne_top hqfin
      ((le_tsum (fun a => ∑' i, q (a, i)) u).trans_eq (tsum_prod' (f := q)).symm)
  rw [(ENNReal.summable_toReal hu).tsum_smul_const, ← ENNReal.tsum_toReal_eq
    (fun i => ne_top_of_le_ne_top hu (le_tsum (fun i => q (u, i)) i))]
  rfl

/-! ### The pointwise bound -/

/-- `J * τ`. -/
noncomputable def jt (L : ℕ) (b : ℝ≥0) : Site → ℝ≥0∞ :=
  (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ twoPoint L b

theorem jt_eq (L : ℕ) (b : ℝ≥0) :
    jt L b = (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ twoPoint L b := by
  unfold jt
  rfl

theorem jt_neg (L : ℕ) (b : ℝ≥0) (z : Site) : jt L b (-z) = jt L b z :=
  conv_neg (fun z => by simp only [Bridge.interaction_neg]) (twoPoint_neg L b) z

private theorem ennreal_mul_inv_le_one (a : ℝ≥0∞) : a * a⁻¹ ≤ 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases ht : a = ⊤
  · simp [ht]
  exact (ENNReal.mul_inv_cancel h0 ht).le

theorem extCoef_le (L : ℕ) (b : ℝ≥0) (A : Finset Site) (y : Site) :
    extCoef L b A y ≤ ∑ a ∈ A, jt L b (y - a) := by
  classical
  have hm : ∀ a z, Measurable fun ω : Bond → Bool => (cluster ω y).indicator
      (fun z => ENNReal.ofReal (interaction L (z - a))) z := by
    intro a z
    have hs : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω y} :=
      Bridge.measurable_cluster y (measurableSet_mem z)
    simp only [Set.indicator_apply]
    exact Measurable.ite hs measurable_const measurable_const
  calc extCoef L b A y
      ≤ ∫⁻ ω, mergeRate L (A : Set Site) (cluster ω y) ∂percolationMeasure L b :=
        lintegral_mono fun ω => Auxiliary2966.mergeRate_mono L A (Auxiliary214.clusterOff_subset A ω y)
    _ = ∫⁻ ω, ∑ a ∈ A, ∑' z, (cluster ω y).indicator
          (fun z => ENNReal.ofReal (interaction L (z - a))) z ∂percolationMeasure L b := by
        simp_rw [Auxiliary2966.mergeRate_as_sum]
    _ = ∑ a ∈ A, ∑' z, ENNReal.ofReal (interaction L (z - a)) * twoPoint L b (z - y) := by
        rw [lintegral_finsetSum _ (fun a _ => Measurable.tsum fun z => hm a z)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [lintegral_tsum fun z => (hm a z).aemeasurable]
        refine tsum_congr fun z => ?_
        have : ∀ ω, (cluster ω y).indicator (fun z => ENNReal.ofReal (interaction L (z - a))) z =
            {ω : Bond → Bool | z ∈ cluster ω y}.indicator
              (fun _ => ENNReal.ofReal (interaction L (z - a))) ω := by
          intro ω
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        simp_rw [this]
        have hs : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω y} :=
          Bridge.measurable_cluster y (measurableSet_mem z)
        rw [lintegral_indicator_const hs, Auxiliary214.measure_mem_cluster]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [jt, Auxiliary523.conv_eq, ← (Equiv.addRight a).tsum_eq]
        refine tsum_congr fun z => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [show z + a - y = -(y - a - z) by abel, twoPoint_neg]

theorem pair_sum (g : Site → ℝ≥0∞) (hg : ∀ z, g (-z) = g z) (A : Finset Site) (u : Site) :
    ∑' z, (∑ a ∈ A, g (z - a)) * (∑ a' ∈ A, g (z - u - a')) =
      ∑ a ∈ A, ∑ a' ∈ A, (g ⋆ᵣ₊ g) (u + a' - a) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Auxiliary523.conv_eq, ← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← hg (z + a - u - a')]
  congr 2
  abel

theorem weight_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) (A : Finset Site) :
    rootWeight L b A * ENNReal.ofReal (scale L b A) ^ 2 ≤
      ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹) *
        (rootProb L b A * (A.card : ℝ≥0∞)⁻¹) := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [rootWeight]
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have e1 : (A.card : ℝ≥0∞) * (susceptibility L b)⁻¹ * ENNReal.ofReal (scale L b A) ^ 2 =
      ENNReal.ofReal (A.card * (chiReal L b)⁻¹ * scale L b A ^ 2) := by
    rw [chi_eq hb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hχ,
      ← ENNReal.ofReal_pow (scale_nonneg hG.le A), ← ENNReal.ofReal_mul hn.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have e2 : ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹) * (A.card : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹ * (A.card : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn,
      ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  calc rootWeight L b A * ENNReal.ofReal (scale L b A) ^ 2
      = rootProb L b A * ((A.card : ℝ≥0∞) * (susceptibility L b)⁻¹ *
          ENNReal.ofReal (scale L b A) ^ 2) := by
        rw [rootWeight, div_eq_mul_inv]
        ring
    _ = rootProb L b A * (ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹) *
          (A.card : ℝ≥0∞)⁻¹) := by
        rw [e1, e2]
        congr 2
        unfold scale
        field_simp
    _ = _ := by ring

/-- The transported mass `|B|⁻¹ ∑_(y ∈ B) H(u + y - w)`. -/
noncomputable def transportF (H : Site → ℝ≥0∞) (u : Site) (p : Set Site × Site) : ℝ≥0∞ :=
  (p.1.encard : ℝ≥0∞)⁻¹ * ∑' y : p.1, H (u + y - p.2)

theorem transport {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (H : Site → ℝ≥0∞) (u : Site) :
    ∑' A, rootProb L b A * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, ∑ a' ∈ A, H (u + a' - a)) ≤
      ∑' y, twoPoint L b y * H (u + y) := by
  classical
  have hF : ∀ B w x, transportF H u ((· + x) '' B, w + x) = transportF H u (B, w) := by
    intro B w x
    simp only [transportF]
    rw [(add_left_injective x).injOn.encard_image,
      tsum_image (fun y => H (u + y - (w + x))) (add_left_injective x).injOn]
    congr 1
    refine tsum_congr fun y => ?_
    congr 1
    abel
  have h := lintegral_tsum_cluster_of_invariant hb (transportF H u) hF
  have hl : ∫⁻ ω, ∑' w : cluster ω 0, transportF H u (cluster ω 0, w) ∂percolationMeasure L b =
      ∑' A, rootProb L b A * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, ∑ a' ∈ A, H (u + a' - a)) := by
    rw [lintegral_comp_cluster_eq_tsum hb (fun B => ∑' w : B, transportF H u (B, w))]
    refine tsum_congr fun A => ?_
    congr 1
    simp only [transportF, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [ENNReal.tsum_mul_left, Finset.tsum_subtype' A (fun w => ∑' y : (A : Set Site), H (u + y - w))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.tsum_subtype' A (fun y => H (u + y - a))]
  have hr : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * transportF H u (cluster ω 0, 0) ∂percolationMeasure L b ≤
      ∑' y, twoPoint L b y * H (u + y) := by
    calc _ ≤ ∫⁻ ω, ∑' y : cluster ω 0, H (u + y) ∂percolationMeasure L b := by
          refine lintegral_mono fun ω => ?_
          simp only [transportF, sub_zero]
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (by positivity) (ennreal_mul_inv_le_one _)
      _ = _ := by
          simp_rw [tsum_subtype (cluster _ 0) (fun y => H (u + y))]
          have hs (y : Site) : MeasurableSet {ω : Bond → Bool | y ∈ cluster ω 0} :=
            Bridge.measurable_cluster 0 (measurableSet_mem y)
          have he (y : Site) (ω : Bond → Bool) : (cluster ω 0).indicator (fun y => H (u + y)) y =
              {ω : Bond → Bool | y ∈ cluster ω 0}.indicator (fun _ => H (u + y)) ω := by
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          simp_rw [he]
          rw [lintegral_tsum fun y => (measurable_const.indicator (hs y)).aemeasurable]
          refine tsum_congr fun y => ?_
          rw [lintegral_indicator_const (hs y), mul_comm]
          rfl
  rw [← hl, h]
  exact hr

theorem kappa_le_tau {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) (u : Site) :
    kappa L b u ≤ ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹) *
      (twoPoint L b ⋆ᵣ₊ (jt L b ⋆ᵣ₊ jt L b)) u := by
  let c := ENNReal.ofReal ((flowG L b ^ 2 * chiReal L b ^ 3)⁻¹)
  let g := jt L b
  have hstep (A : Finset Site) : ∑' z, sqW L b (A, (z, z - u)) ≤
      c * (rootProb L b A * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, ∑ a' ∈ A, (g ⋆ᵣ₊ g) (u + a' - a))) := by
    calc ∑' z, sqW L b (A, (z, z - u))
        ≤ ∑' z, (rootWeight L b A * ENNReal.ofReal (scale L b A) ^ 2) *
            ((∑ a ∈ A, g (z - a)) * (∑ a' ∈ A, g (z - u - a'))) := by
          refine tsum_le_tsum fun z => ?_
          simp only [sqW, attW]
          calc rootWeight L b A * (ENNReal.ofReal (scale L b A) * extCoef L b A z *
                (ENNReal.ofReal (scale L b A) * extCoef L b A (z - u)))
              = (rootWeight L b A * ENNReal.ofReal (scale L b A) ^ 2) *
                  (extCoef L b A z * extCoef L b A (z - u)) := by ring
            _ ≤ _ := mul_le_mul_right (mul_le_mul' (extCoef_le L b A z)
                (extCoef_le L b A (z - u))) _
      _ = (rootWeight L b A * ENNReal.ofReal (scale L b A) ^ 2) *
            ∑ a ∈ A, ∑ a' ∈ A, (g ⋆ᵣ₊ g) (u + a' - a) := by
          rw [ENNReal.tsum_mul_left, pair_sum g (jt_neg L b) A u]
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_left (by simpa only [mul_assoc] using weight_le hb hG A) _
  calc kappa L b u = ∑' A : Finset Site, ∑' z, sqW L b (A, (z, z - u)) := tsum_prod'
    _ ≤ ∑' A, c * (rootProb L b A *
          ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, ∑ a' ∈ A, (g ⋆ᵣ₊ g) (u + a' - a))) :=
        tsum_le_tsum hstep
    _ ≤ c * ∑' y, twoPoint L b y * (g ⋆ᵣ₊ g) (u + y) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (transport hb _ u) _
    _ = _ := by
        congr 1
        rw [Auxiliary523.conv_eq, ← (Equiv.neg Site).tsum_eq]
        refine tsum_congr fun y => ?_
        simp only [Equiv.neg_apply, twoPoint_neg, sub_eq_add_neg]
        rfl

end Auxiliary601
end Z6
