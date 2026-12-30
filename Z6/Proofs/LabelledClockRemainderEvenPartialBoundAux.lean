module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.Brackets
import Z6.Foundations.Rerooting
import Z6.Bridge.Law

/-!
# Labelled clock remainder, even partial bound: the internal opening term

Auxiliary for clk:remainder-curvature#derivative-bounds.

The internal opening term is a Fourier series in the physical frequency. Its coefficients are the
opening jumps of the clock test weighted by the exterior label law. The displaced internal bond
moment bounds the weighted coefficient sum, so the series is smooth of every order up to `2j` with
line derivative bounds. Measurability of the coefficients uses the finite root cluster
decomposition. The Fourier series estimates are those of PhasedPathRemainderSpatialBounds.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2580

noncomputable section

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

variable {L : ℕ} {β : ℝ≥0}

/-- The opening jump of a clock test across the closed internal bonds of a seed. -/
def jump (L : ℕ) (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) (b c : Site) : ℂ :=
  ∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
    (bondRate L e : ℂ) * (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))

/-- The exterior label weight of an ordered pair of exterior marks. -/
def cs (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) (p : Site × Site) : ℝ :=
  F18.contactSum L F b c fun x y => vertexDeficit L β F x p.1 y p.2

/-- The configuration-level Fourier coefficient of the internal opening term. -/
def coef (L : ℕ) (β : ℝ≥0) (ψ : ℕ → ℂ) (ω : Bond → Bool) (p : Site × Site) : ℂ :=
  finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, jump L ψ ω F b c * (cs L β F b c p : ℂ)) (cluster ω 0) /
    (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)

theorem cs_nonneg (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) (p : Site × Site) :
    0 ≤ cs L β F b c p :=
  tsum_nonneg fun _ => tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)

theorem summable_cs (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    Summable (cs L β F b c) := by
  have h := Auxiliary884.exteriorLabels_mass hβ F b c
  unfold F18.exteriorLabels at h
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one] at h
  have hs := ENNReal.summable_toReal (f := fun p => ENNReal.ofReal (cs L β F b c p))
    (by simpa only [cs] using h ▸ ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (cs_nonneg L β F b c _)] using hs

theorem contraction_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (F : Finset Site) (b c : Site) :
    (∑' x : {v : Site // v ∉ F}, ∑' y : {v : Site // v ∉ F},
        (interaction L (x.val - b) : ℂ) * (interaction L (y.val - c) : ℂ) *
          ∑' x' : Site, ∑' y' : Site,
            mFourier (y' - x') θ * (vertexDeficit L β F x.val x' y.val y' : ℂ)) =
      ∑' p : Site × Site, (cs L β F b c p : ℂ) * mFourier (p.2 - p.1) θ := by
  rw [← Auxiliary884.exteriorLabels_phase hβ θ F b c]
  unfold clockLabelledG F18.exteriorLabels
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun p => ?_
  change (ENNReal.ofReal (cs L β F b c p)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (cs_nonneg L β F b c p), Complex.real_smul]

theorem enorm_mul_eq {𝕜 : Type*} [NormedDivisionRing 𝕜] (a b : 𝕜) :
    ‖a * b‖ₑ = ‖a‖ₑ * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]

theorem summable_cs_phase (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (F : Finset Site) (b c : Site) :
    Summable fun p : Site × Site => (cs L β F b c p : ℂ) * mFourier (p.2 - p.1) θ :=
  (summable_cs hβ F b c).of_norm_bounded fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cs_nonneg L β F b c p)]
    exact mul_le_of_le_one_right (cs_nonneg L β F b c p) (Auxiliary23.norm_mFourier_apply_le _ _)

theorem integrand_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ψ : ℕ → ℂ)
    (θ : UnitAddTorus (Fin 6)) (ω : Bond → Bool) :
    finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, jump L ψ ω F b c *
        ∑' x : {v : Site // v ∉ F}, ∑' y : {v : Site // v ∉ F},
          (interaction L (x.val - b) : ℂ) * (interaction L (y.val - c) : ℂ) *
            ∑' x' : Site, ∑' y' : Site,
              mFourier (y' - x') θ * (vertexDeficit L β F x.val x' y.val y' : ℂ)) (cluster ω 0) /
        (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) =
      ∑' p : Site × Site, coef L β ψ ω p * mFourier (p.2 - p.1) θ := by
  unfold coef
  by_cases hK : (cluster ω 0).Finite
  · obtain ⟨F, hF⟩ := hK.exists_finset_coe
    rw [← hF, finLift_coe]
    simp only [finLift_coe]
    simp_rw [contraction_eq hβ θ F]
    set d := ((((F : Set Site)).encard : ℝ≥0∞).toReal : ℂ)
    have hs (b c : Site) := summable_cs_phase hβ θ F b c
    calc (∑ b ∈ F, ∑ c ∈ F, jump L ψ ω F b c *
          ∑' p : Site × Site, (cs L β F b c p : ℂ) * mFourier (p.2 - p.1) θ) / d
        = (∑' p : Site × Site, ∑ b ∈ F, ∑ c ∈ F,
            jump L ψ ω F b c * ((cs L β F b c p : ℂ) * mFourier (p.2 - p.1) θ)) / d := by
          congr 1
          rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => (hs b c).mul_left _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Summable.tsum_finsetSum fun c _ => (hs b c).mul_left _]
          exact Finset.sum_congr rfl fun c _ => (tsum_mul_left).symm
      _ = _ := by
          rw [← tsum_div_const]
          refine tsum_congr fun p => ?_
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
  · simp [finLift, hK]

theorem measurable_finLift_cluster' {R : Type*} [Zero R] [MeasurableSpace R]
    (T : Finset Site → (Bond → Bool) → R) (hT : ∀ F, Measurable (T F)) :
    Measurable fun ω => finLift (fun F => T F ω) (cluster ω 0) := by
  intro s hs
  have h : (fun ω => finLift (fun F => T F ω) (cluster ω 0)) ⁻¹' s =
      (⋃ F : Finset Site, {ω | cluster ω 0 = (F : Set Site)} ∩ T F ⁻¹' s) ∪
        ((⋃ F : Finset Site, {ω | cluster ω 0 = (F : Set Site)})ᶜ ∩ {_ω | (0 : R) ∈ s}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
      not_exists]
    by_cases hK : (cluster ω 0).Finite
    · obtain ⟨F, hF⟩ := hK.exists_finset_coe
      rw [← hF, finLift_coe]
      constructor
      · intro h
        exact Or.inl ⟨F, rfl, h⟩
      · rintro (⟨G, hG, h⟩ | ⟨h, _⟩)
        · rwa [Finset.coe_inj.mp hG]
        · exact absurd rfl (h F)
    · have hne (F : Finset Site) : cluster ω 0 ≠ (F : Set Site) := fun h =>
        hK (h ▸ F.finite_toSet)
      simp only [finLift, hK, dite_false]
      constructor
      · intro h
        exact Or.inr ⟨hne, h⟩
      · rintro (⟨G, hG, _⟩ | ⟨_, h⟩)
        · exact absurd hG (hne G)
        · exact h
  rw [h]
  exact (MeasurableSet.iUnion fun F => (measurableSet_cluster_eq 0 _).inter (hT F hs)).union
    ((MeasurableSet.iUnion fun F => measurableSet_cluster_eq 0 _).compl.inter
      (MeasurableSet.const _))

theorem measurable_jump (ψ : ℕ → ℂ) (F : Finset Site) (b c : Site) :
    Measurable fun ω => jump L ψ ω F b c := by
  have h : (fun ω => jump L ψ ω F b c) = fun ω => Auxiliary884.jumpSum L ψ ω F b c :=
    funext fun ω => Auxiliary884.jump_eq L ψ ω F b c
  rw [h]
  unfold Auxiliary884.jumpSum
  refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  · exact measurable_const.mul (((measurable_of_countable ψ).comp
      ((Auxiliary631.measurable_pivotalDist b c).comp measurable_update_left)).sub
      ((measurable_of_countable ψ).comp (Auxiliary631.measurable_pivotalDist b c)))

theorem measurable_coef (ψ : ℕ → ℂ) (p : Site × Site) :
    Measurable fun ω => coef L β ψ ω p := by
  unfold coef
  refine (measurable_finLift_cluster' (fun F ω => ∑ b ∈ F, ∑ c ∈ F,
    jump L ψ ω F b c * (cs L β F b c p : ℂ)) fun F => Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun c _ => (measurable_jump ψ F b c).mul_const _).div ?_
  exact Complex.measurable_ofReal.comp measurable_encard_cluster.ennreal_toReal

theorem opening_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ψ : ℕ → ℂ)
    (θ : UnitAddTorus (Fin 6)) :
    labelledInternalOpening L β (fun d => mFourier d θ) ψ =
      ∫ ω, ∑' p : Site × Site, coef L β ψ ω p * mFourier (p.2 - p.1) θ
        ∂percolationMeasure L β := by
  unfold labelledInternalOpening rootBracketComplex
  exact integral_congr_ae (.of_forall fun ω => integrand_eq hβ ψ θ ω)

/-- The displacement weight `w_j(v) = (1+|v|/ξ)^(2j)`. -/
def wt (ξ : ℝ) (j : ℕ) (v : Site) : ℝ≥0 := Real.toNNReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j))

/-- The weighted exterior contraction of the displaced internal-bond moment. -/
def gD (L : ℕ) (β : ℝ≥0) (ξ : ℝ) (j : ℕ) (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
    ENNReal.ofReal (interaction L ((x : Site) - b)) *
      ENNReal.ofReal (interaction L ((y : Site) - c)) *
      ∑' x' : Site, ∑' y' : Site,
        (wt ξ j (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ

/-- The total opening rate weighted by the absolute change of the clock test. -/
def Jn (L : ℕ) (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
    ENNReal.ofReal (bondRate L e) *
      ‖ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c)‖ₑ

theorem jump_le (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) (b c : Site) :
    ‖jump L ψ ω F b c‖ₑ ≤ Jn L ψ ω F b c := by
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun e => le_of_eq ?_)
  rw [enorm_mul_eq, ← ofReal_norm (bondRate L e : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Auxiliary631.bondRate_nonneg L e)]

theorem cs_le (F : Finset Site) (b c : Site) (p : Site × Site) :
    ENNReal.ofReal (cs L β F b c p) ≤
      ∑' x : {v : Site // v ∉ F}, ∑' y : {v : Site // v ∉ F},
        ENNReal.ofReal (interaction L (x.val - b)) * ENNReal.ofReal (interaction L (y.val - c)) *
          ‖vertexDeficit L β F x.val p.1 y.val p.2‖ₑ := by
  refine (Real.ofReal_le_eNorm _).trans ?_
  unfold cs F18.contactSum
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun y => le_of_eq ?_))
  rw [enorm_mul_eq, enorm_mul_eq, Real.eNorm_eq_ofReal (Bridge.interaction_nonneg L _),
    Real.eNorm_eq_ofReal (Bridge.interaction_nonneg L _)]

theorem cs_weighted_le (ξ : ℝ) (j : ℕ) (F : Finset Site) (b c : Site) :
    ∑' p : Site × Site, ENNReal.ofReal (cs L β F b c p) * (wt ξ j (p.2 - p.1) : ℝ≥0∞) ≤
      gD L β ξ j F b c := by
  let A (x y : {v : Site // v ∉ F}) (p : Site × Site) :=
    ENNReal.ofReal (interaction L (x.val - b)) * ENNReal.ofReal (interaction L (y.val - c)) *
      ‖vertexDeficit L β F x.val p.1 y.val p.2‖ₑ
  calc _ ≤ ∑' p : Site × Site, (∑' x, ∑' y, A x y p) * (wt ξ j (p.2 - p.1) : ℝ≥0∞) :=
        tsum_le_tsum fun p => mul_le_mul' (cs_le F b c p) le_rfl
    _ = ∑' p : Site × Site, ∑' x, ∑' y, A x y p * (wt ξ j (p.2 - p.1) : ℝ≥0∞) := by
        simp only [ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' y, ∑' p : Site × Site, A x y p * (wt ξ j (p.2 - p.1) : ℝ≥0∞) := by
        rw [tsum_comm]
        exact tsum_congr fun x => tsum_comm
    _ = _ := by
        unfold gD
        refine tsum_congr fun x => tsum_congr fun y => ?_
        rw [tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x' => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y' => ?_
        simp only [A]
        ring

theorem weighted_le (ψ : ℕ → ℂ) (ξ : ℝ) (j : ℕ) (ω : Bond → Bool) :
    ∑' p : Site × Site, ‖coef L β ψ ω p‖ₑ * (wt ξ j (p.2 - p.1) : ℝ≥0∞) ≤
      finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, Jn L ψ ω F b c * gD L β ξ j F b c) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞) := by
  by_cases hK : (cluster ω 0).Finite
  · obtain ⟨F, hF⟩ := hK.exists_finset_coe
    unfold coef
    rw [← hF, finLift_coe]
    simp only [finLift_coe]
    have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨0, by rw [← Finset.mem_coe, hF]; exact mem_cluster_self ω 0⟩)
    have henc : ((F : Set Site).encard : ℝ≥0∞) = F.card := by
      simp [Set.encard_coe_eq_coe_finsetCard]
    have hnorm (z : ℂ) : ‖z / ((F.card : ℝ) : ℂ)‖ₑ = ‖z‖ₑ / F.card := by
      rw [← ofReal_norm, ← ofReal_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]
    simp only [henc, ENNReal.toReal_natCast, hnorm]
    simp only [ENNReal.div_eq_inv_mul, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    calc ∑' p : Site × Site, ‖∑ b ∈ F, ∑ c ∈ F, jump L ψ ω F b c * (cs L β F b c p : ℂ)‖ₑ *
          (wt ξ j (p.2 - p.1) : ℝ≥0∞)
        ≤ ∑' p : Site × Site, (∑ b ∈ F, ∑ c ∈ F, ‖jump L ψ ω F b c‖ₑ *
            ENNReal.ofReal (cs L β F b c p)) * (wt ξ j (p.2 - p.1) : ℝ≥0∞) := by
          refine tsum_le_tsum fun p => mul_le_mul' ?_ le_rfl
          refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
            (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => le_of_eq ?_))
          rw [enorm_mul_eq, ← ofReal_norm (cs L β F b c p : ℂ), Complex.norm_real,
            Real.norm_of_nonneg (cs_nonneg L β F b c p)]
      _ = ∑ b ∈ F, ∑ c ∈ F, ‖jump L ψ ω F b c‖ₑ * ∑' p : Site × Site,
            ENNReal.ofReal (cs L β F b c p) * (wt ξ j (p.2 - p.1) : ℝ≥0∞) := by
          simp only [Finset.sum_mul]
          rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun p => mul_assoc _ _ _
      _ ≤ _ := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          mul_le_mul' (jump_le ψ ω F b c) (cs_weighted_le ξ j F b c)
  · simp [coef, finLift, hK]

theorem lintegral_le (ψ : ℕ → ℂ) (ξ : ℝ) (j : ℕ) :
    ∑' p : Site × Site, (∫⁻ ω, ‖coef L β ψ ω p‖ₑ ∂percolationMeasure L β) *
        (wt ξ j (p.2 - p.1) : ℝ≥0∞) ≤
      rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, Jn L ψ ω F b c * gD L β ξ j F b c) := by
  calc _ = ∑' p : Site × Site, ∫⁻ ω, ‖coef L β ψ ω p‖ₑ * (wt ξ j (p.2 - p.1) : ℝ≥0∞)
          ∂percolationMeasure L β :=
        tsum_congr fun p => (lintegral_mul_const _ (measurable_coef ψ p).eNorm).symm
    _ = ∫⁻ ω, ∑' p : Site × Site, ‖coef L β ψ ω p‖ₑ * (wt ξ j (p.2 - p.1) : ℝ≥0∞)
          ∂percolationMeasure L β :=
        (lintegral_tsum fun p => ((measurable_coef ψ p).eNorm.mul_const _).aemeasurable).symm
    _ ≤ _ := by
        unfold rootBracket
        exact lintegral_mono fun ω => weighted_le ψ ξ j ω

theorem one_le_wt {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (v : Site) : 1 ≤ (wt ξ j v : ℝ≥0∞) := by
  change 1 ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

private theorem W_le_wt {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (v : Site) :
    W ξ (2 * j) v ≤ (wt ξ j v : ℝ≥0∞) := by
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)

private theorem ctrl_cmul {m : ℕ} {ξ : ℝ} {f : Space → ℂ} {a : ℝ≥0∞} (hf : Ctrl m ξ f a) (c : ℂ) :
    Ctrl m ξ (fun x => c * f x) (‖c‖ₑ * a) := by
  intro h
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    exact ⟨contDiff_const, fun k _ x => by simp⟩
  have ha : a ≠ ⊤ := by
    rintro rfl
    exact h (ENNReal.mul_top (by simpa using hc))
  obtain ⟨hd, hm⟩ := hf ha
  refine ⟨contDiff_const.mul hd, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun u : Space => c • f u) x‖ₑ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := k) (hd.contDiffAt.of_le (by exact_mod_cast hk)),
    mul_assoc]
  exact (eNorm_smul_le ..).trans (mul_le_mul' le_rfl (hm k hk x))

/-- The internal opening term of the labelled remainder is smooth in the physical frequency,
and its line derivatives up to order `2j` are bounded by the displaced internal-bond moment. -/
private theorem internal_jet (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (j : ℕ) (ψ : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      Jn L ψ ω F b c * gD L β (corrLength L β) j F b c) ≤ ENNReal.ofReal B)
    (k : Space) :
    Jet (2 * j) (corrLength L β) k (fun k => labelledInternalOpening L β
      (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) ψ) B := by
  set ξ := corrLength L β
  let a (p : Site × Site) := ∫ ω, coef L β ψ ω p ∂percolationMeasure L β
  have hQ := (lintegral_le (L := L) (β := β) ψ ξ j).trans hbound
  have hI : (fun k : Space => labelledInternalOpening L β
      (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) ψ) =
      fun k => ∑' p : Site × Site, a p * F16.latticePhase k (p.2 - p.1) := by
    funext k
    rw [opening_eq hβ ψ, integral_tsum
      (fun p => ((measurable_coef ψ p).mul_const _).aestronglyMeasurable) ?_]
    · refine tsum_congr fun p => ?_
      rw [integral_mul_const, Auxiliary855.phase_eq]
      rfl
    · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
        ((tsum_le_tsum fun p => ?_).trans hQ)
      calc ∫⁻ ω, ‖coef L β ψ ω p * mFourier (p.2 - p.1) (F19.rescaledTorusFrequency 1 k)‖ₑ
            ∂percolationMeasure L β
          ≤ ∫⁻ ω, ‖coef L β ψ ω p‖ₑ ∂percolationMeasure L β := by
            refine lintegral_mono fun ω => ?_
            rw [enorm_mul_eq]
            refine mul_le_of_le_one_right' ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Auxiliary23.norm_mFourier_apply_le _ _)
        _ ≤ _ := le_mul_of_one_le_right' (one_le_wt hξ j _)
  rw [hI]
  have hc : Ctrl (2 * j) ξ (fun k => ∑' p : Site × Site, a p * F16.latticePhase k (p.2 - p.1))
      (∑' p : Site × Site, ‖a p‖ₑ * W ξ (2 * j) (p.2 - p.1)) :=
    ctrl_sum fun p => ctrl_cmul (phase hξ (2 * j) (p.2 - p.1)) (a p)
  have hle : ∑' p : Site × Site, ‖a p‖ₑ * W ξ (2 * j) (p.2 - p.1) ≤ ENNReal.ofReal B :=
    (tsum_le_tsum fun p => mul_le_mul' (eNorm_integral_le_lintegral_eNorm _)
      (W_le_wt hξ j _)).trans hQ
  exact (hc.mono hle).jet hB hξ

private theorem iteratedDeriv_line_add {g h : EuclideanSpace ℝ (Fin 6) → ℂ}
    {k v : EuclideanSpace ℝ (Fin 6)} {n : ℕ}
    (hg : ContDiffAt ℝ n g k) (hh : ContDiffAt ℝ n h k) :
    iteratedDeriv n (fun a : ℝ => g (k + a • v) + h (k + a • v)) 0 =
      iteratedDeriv n (fun a : ℝ => g (k + a • v)) 0 +
        iteratedDeriv n (fun a : ℝ => h (k + a • v)) 0 := by
  have hl : ContDiffAt ℝ n (fun a : ℝ => k + a • v) 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hg' : ContDiffAt ℝ n (fun a : ℝ => g (k + a • v)) 0 :=
    ContDiffAt.comp (g := g) (0 : ℝ) (by simpa using hg) hl
  have hh' : ContDiffAt ℝ n (fun a : ℝ => h (k + a • v)) 0 :=
    ContDiffAt.comp (g := h) (0 : ℝ) (by simpa using hh) hl
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  have := iteratedFDeriv_add_apply hg' hh'
  rw [show (fun a : ℝ => g (k + a • v) + h (k + a • v)) =
      (fun a : ℝ => g (k + a • v)) + (fun a : ℝ => h (k + a • v)) from rfl, this]
  rfl

/-- The displaced moment `χ⁴ G^(1/2)` is at most `λ⁻² G χ U₂` up to the growth constant. -/
private theorem unit_key {G χ lam cw : ℝ} (hG : 0 < G) (hχ : 0 < χ) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (hcw : 0 < cw) (hw : cw * lam ^ (0.287 : ℝ) ≤ G) :
    χ ^ 4 * G ^ (1 / 2 : ℝ) ≤
      cw ^ (-(5 / 2 : ℝ)) * lam ^ (-(2 : ℤ)) * (G * χ * (χ * (G * χ) ^ 2 * lam)) := by
  have h52 : cw ^ (5 / 2 : ℝ) * lam ≤ G ^ (5 / 2 : ℝ) := by
    calc cw ^ (5 / 2 : ℝ) * lam ≤ cw ^ (5 / 2 : ℝ) * (lam ^ (0.287 : ℝ)) ^ (5 / 2 : ℝ) := by
          gcongr
          rw [← Real.rpow_mul hl.le]
          calc lam = lam ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ lam ^ ((0.287 : ℝ) * (5 / 2)) :=
              Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num)
      _ = (cw * lam ^ (0.287 : ℝ)) ^ (5 / 2 : ℝ) := (Real.mul_rpow hcw.le (by positivity)).symm
      _ ≤ G ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hw (by norm_num)
  have hG3 : G ^ (3 : ℕ) = G ^ (1 / 2 : ℝ) * G ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add hG, ← Real.rpow_natCast]
    norm_num
  have hc : 0 < cw ^ (5 / 2 : ℝ) := by positivity
  have hg : 0 < G ^ (1 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg hcw.le, zpow_neg, zpow_ofNat,
    show G * χ * (χ * (G * χ) ^ 2 * lam) = G ^ (3 : ℕ) * χ ^ 4 * lam by ring, hG3]
  have h1 : 1 ≤ G ^ (5 / 2 : ℝ) / (cw ^ (5 / 2 : ℝ) * lam) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc χ ^ 4 * G ^ (1 / 2 : ℝ) ≤ χ ^ 4 * G ^ (1 / 2 : ℝ) *
        (G ^ (5 / 2 : ℝ) / (cw ^ (5 / 2 : ℝ) * lam)) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = _ := by
        field_simp

end

end Auxiliary2580

end Z6

end
