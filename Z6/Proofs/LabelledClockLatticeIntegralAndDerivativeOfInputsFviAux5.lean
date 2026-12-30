module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux4
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux2
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux3
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux4
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MomentGeneratorAux
import Z6.Combinatorics.PivotalMonotone

/-!
# The phased box bracket converges to the lattice bracket

The phased box bracket of the finite-volume identity is the average over the roots `r` of the box
of the root term of the window `Λ_n - r` (translation invariance of the percolation law). The root
term converges uniformly on `[0, β₂]` along finite windows (`root_tendsto`), so the free-box
average converges uniformly (`uniform_box_average`). This gives the limits `(μ)` and `(S)` of
`box_limits_of_terms` at once: the test may grow linearly in the clock, as the clock generator
test does.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### Translation of the window functionals -/

theorem mem_image_add_iff {D : Finset Site} {r x : Site} : x + r ∈ D.image (· + r) ↔ x ∈ D :=
  (add_left_injective r).mem_finset_image

theorem window_shift (D : Finset Site) (r : Site) (η : Bond → Bool) :
    Auxiliary818.window (D.image (· + r)) (shiftConfig r η) = shiftConfig r (Auxiliary818.window D η) := by
  classical
  funext e'
  obtain ⟨e, rfl⟩ := (bondTranslate r).surjective e'
  have hiff : (∀ u ∈ (bondTranslate r e).1, u ∈ D.image (· + r)) ↔ ∀ u ∈ e.1, u ∈ D := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b => simp only [bondTranslate_mk, Sym2.forall_mem_pair, mem_image_add_iff]
  simp only [Auxiliary818.window, shiftConfig_apply_bondTranslate, hiff]

/-- Translation of the pivotal distance. -/
theorem pivotal_shift' (z : Site) (ω : Bond → Bool) (x y : Site) :
    pivotalDist (shiftConfig z ω) (x + z) (y + z) = pivotalDist ω x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z ω) (bondTranslate z e) false =
        shiftConfig z (Function.update ω e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  have heq : pivotalBonds (shiftConfig z ω) (x + z) (y + z) =
      (bondTranslate z) '' pivotalBonds ω x y := by
    ext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
      shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]
  rw [pivotalDist, heq, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

theorem measure_window_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (r : Site)
    (Q : (Bond → Bool) → Prop) :
    percolationMeasure L β {ω | Q (Auxiliary818.window (D.image (· + r)) ω)} =
      percolationMeasure L β {ω | Q (shiftConfig r (Auxiliary818.window D ω))} := by
  rw [← (measurePreserving_shiftConfig L β r).measure_preimage_equiv
    {ω | Q (Auxiliary818.window (D.image (· + r)) ω)}]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, window_shift]

theorem mem_clusterOff_shift (U : Finset Site) (r : Site) (η : Bond → Bool) (x y : Site) :
    y + r ∈ clusterOff (U.image (· + r)) (shiftConfig r η) (x + r) ↔ y ∈ clusterOff U η x := by
  rw [Auxiliary276.clusterOff_shiftConfig]
  exact (add_left_injective r).mem_set_image

theorem thinDeficit_shift (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (r x x' y y' : Site) :
    thinDeficit L β (Auxiliary818.window (D.image (· + r))) (U.image (· + r)) (x + r) (x' + r)
        (y + r) (y' + r) = thinDeficit L β (Auxiliary818.window D) U x x' y y' := by
  simp only [thinDeficit]
  rw [measure_window_shift L β D r (fun η => x' + r ∈ clusterOff (U.image (· + r)) η (x + r)),
    measure_window_shift L β D r (fun η => y' + r ∈ clusterOff (U.image (· + r)) η (y + r)),
    measure_window_shift L β D r (fun η => x' + r ∈ clusterOff (U.image (· + r)) η (x + r) ∧
      y' + r ∈ clusterOff (U.image (· + r)) η (y + r) ∧
        y + r ∉ clusterOff (U.image (· + r)) η (x + r))]
  simp only [mem_clusterOff_shift]

theorem boxLabel_shift (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (f : Site → ℂ) (r x y : Site) :
    boxLabel L β (D.image (· + r)) (U.image (· + r)) f (x + r) (y + r) =
      boxLabel L β D U f x y := by
  simp only [boxLabel]
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [add_sub_add_right_eq_sub, thinDeficit_shift]

theorem boxContact_shift (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (f : Site → ℂ) (r b c : Site) :
    boxContact L β (D.image (· + r)) (U.image (· + r)) f (b + r) (c + r) =
      boxContact L β D U f b c := by
  simp only [boxContact]
  rw [← Finset.image_sdiff D U (add_left_injective r),
    Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, boxLabel_shift]

theorem boxPair_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (f : Site → ℂ) (ψ : ℕ → ℂ)
    (r : Site) (η : Bond → Bool) (F : Finset Site) :
    boxPair L β (D.image (· + r)) f ψ (shiftConfig r η) (F.image (· + r)) =
      boxPair L β D f ψ η F := by
  simp only [boxPair]
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pivotal_shift', boxContact_shift]

/-- The root-anchored functional at the root `x`. -/
noncomputable def rootFunAt (x : Site) (H : (Bond → Bool) → Finset Site → ℂ)
    (η : Bond → Bool) : ℂ :=
  finLift (H η) (cluster η x) / (((cluster η x).encard : ℝ≥0∞).toReal : ℂ)

theorem rootFunAt_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (f : Site → ℂ) (ψ : ℕ → ℂ)
    (r : Site) (η : Bond → Bool) :
    rootFunAt r (boxPair L β (D.image (· + r)) f ψ) (shiftConfig r η) =
      rootFun (boxPair L β D f ψ) η := by
  have hK : cluster (shiftConfig r η) r = (· + r) '' cluster η 0 := by
    simpa using cluster_shiftConfig r η 0
  by_cases hfin : (cluster η 0).Finite
  · obtain ⟨F, hF⟩ : ∃ F : Finset Site, cluster η 0 = (F : Set Site) :=
      ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
    have hK' : cluster (shiftConfig r η) r = ((F.image (· + r) : Finset Site) : Set Site) := by
      rw [hK, hF, Finset.coe_image]
    rw [rootFun_coe _ hF]
    simp only [rootFunAt, hK', finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast,
      Finset.card_image_of_injective _ (add_left_injective r), boxPair_shift]
  · have hinf : ¬ (cluster (shiftConfig r η) r).Finite := by
      rw [hK]
      exact fun h => hfin (h.of_finite_image (add_left_injective r).injOn)
    simp [rootFunAt, rootFun, finLift, hfin, hinf]

theorem integral_rootFunAt_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (r : Site) :
    ∫ ω, rootFunAt r (boxPair L β (D.image (· + r)) f ψ) (Auxiliary818.window (D.image (· + r)) ω)
        ∂percolationMeasure L β = boxRoot L β D f ψ := by
  rw [← (measurePreserving_shiftConfig L β r).integral_comp' (fun ω =>
    rootFunAt r (boxPair L β (D.image (· + r)) f ψ) (Auxiliary818.window (D.image (· + r)) ω))]
  simp only [window_shift, rootFunAt_shift]
  rfl

/-- **Translation identity.** The phased box bracket is the box average of the root terms of the
translated windows. -/
theorem boxMuT_eq (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (n : ℕ) (β : ℝ≥0) (ψ : ℕ → ℂ) :
    boxMuT L k n β ψ = ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
      boxRoot L β ((boxSet n).image (· - r))
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) ψ := by
  have h (r : Site) : ∫ ω, rootFunAt r (boxPair L β (boxSet n)
      (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) ψ) (Auxiliary818.window (boxSet n) ω)
        ∂percolationMeasure L β = boxRoot L β ((boxSet n).image (· - r))
          (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) ψ := by
    have hS : boxSet n = ((boxSet n).image (· - r)).image (· + r) := by
      have hid : ((· + r) ∘ (· - r) : Site → Site) = id := funext fun x => sub_add_cancel x r
      rw [Finset.image_image, hid, Finset.image_id]
    conv_lhs => rw [hS]
    exact integral_rootFunAt_shift L β _ _ ψ r
  simp only [← h]
  rfl

/-! ### The limits (μ) and (S) -/

theorem norm_phase_le (θ : UnitAddTorus (Fin 6)) (d : Site) : ‖mFourier d θ‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm _ θ).trans mFourier_norm.le

/-- **Box-to-lattice limit of the phased bracket**, uniformly on `[0, β₂]`, for every test of at most
linear growth in the clock. -/
theorem boxMuT_tendstoUniformlyOn {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) :
    TendstoUniformlyOn (fun n (β : ℝ≥0) => boxMuT L k n β ψ)
      (fun β => labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k) ψ) atTop
      (Set.Iic β₂) := by
  set θ := F19.rescaledTorusFrequency 1 k
  have hf : ∀ d, ‖(fun d => mFourier d θ) d‖ ≤ 1 := fun d => norm_phase_le θ d
  set K₀ := Bψ * (labelBound L β₂).toReal * (rootWeightBound L β₂).toReal
  have hM : ∀ t ∈ Set.Iic β₂, ∀ D, ‖boxRoot L t D (fun d => mFourier d θ) ψ -
      latRoot L t (fun d => mFourier d θ) ψ‖ ≤ 2 * K₀ := by
    intro t ht D
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_root_le hβ₂ hψ ht _ (enorm_boxIntegrand_le hβ₂ ht hf hψ D)
    have h2 := norm_root_le hβ₂ hψ ht _ (enorm_latIntegrand_le hβ₂ ht hf hψ)
    rw [boxRoot, latRoot]
    linarith
  have hfD : TendstoUniformlyOn (fun D t => boxRoot L t D (fun d => mFourier d θ) ψ)
      (fun t => latRoot L t (fun d => mFourier d θ) ψ) atTop (Set.Iic β₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [root_tendsto hβ₂ hf hψ (half_pos hε)] with D hD t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact (hD t ht).trans_lt (half_lt_self hε)
  have h := uniform_box_average (fun t D => boxRoot L t D (fun d => mFourier d θ) ψ)
    (fun t => latRoot L t (fun d => mFourier d θ) ψ) (2 * K₀) hM hfD
  refine (h.congr (Eventually.of_forall fun n t _ => ?_)).congr_right
    fun t _ => latRoot_phase L t θ ψ
  exact (boxMuT_eq L k n t ψ).symm

theorem norm_clockGeneratorTest_le {φ : ℕ → ℂ} {B : ℝ} (hφ : ∀ N, ‖φ N‖ ≤ B) (N : ℕ) :
    ‖clockGeneratorTest φ N‖ ≤ 3 * B * (N + 1) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ 0)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ‖(N : ℂ) * φ N‖ ≤ N * B := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hφ N) hN
  have h2 : ‖∑ j ∈ Finset.range N, φ j‖ ≤ N * B := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => hφ j
    simpa using this
  unfold clockGeneratorTest
  calc _ ≤ ‖(N : ℂ) * φ N‖ + ‖(2 : ℂ) * ∑ j ∈ Finset.range N, φ j‖ := norm_add_le _ _
    _ ≤ N * B + 2 * (N * B) := by
        have h3 : ‖(2 : ℂ) * ∑ j ∈ Finset.range N, φ j‖ ≤ 2 * (N * B) := by
          rw [norm_mul, Complex.norm_ofNat]
          linarith
        linarith
    _ ≤ 3 * B * (N + 1) := by nlinarith

/-- **The limits (μ) and (S)** on an open window `Ioo c e` inside `[0, β₂]`, `β₂ < β_c`, in the shapes
of the hypotheses `hS` and `hμ` of `box_limits_of_terms`. -/
theorem box_limits_mu_S {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    {c e : ℝ} (hce : ∀ t ∈ Set.Ioo c e, t.toNNReal ≤ β₂) :
    TendstoUniformlyOn (fun n (t : ℝ) => boxMuT L k n t.toNNReal (clockGeneratorTest φ))
      (fun t => labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k)
        (clockGeneratorTest φ)) atTop (Set.Ioo c e) ∧
    ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
      (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ)) := by
  obtain ⟨B, hB⟩ := hφ
  have hB' : ∀ N, ‖φ N‖ ≤ B := fun N => hB ⟨N, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  have hreal {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) :
      TendstoUniformlyOn (fun n (t : ℝ) => boxMuT L k n t.toNNReal ψ)
        (fun t => labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) ψ) atTop
        (Set.Ioo c e) :=
    ((boxMuT_tendstoUniformlyOn hβ₂ k hψ).comp Real.toNNReal).mono fun t ht => hce t ht
  refine ⟨hreal (norm_clockGeneratorTest_le hB'), fun t ht => ?_⟩
  have hφ1 : ∀ N : ℕ, ‖φ N‖ ≤ B * ((N : ℝ) + 1) := fun N =>
    (hB' N).trans (le_mul_of_one_le_right hB0 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
  exact (hreal hφ1).tendsto_at ht

/-- **(μ) and (S) around an intensity of the compact window.** For `0 < β ≤ β₂ < β_c` there is
an open window `Ioo c e ∋ β` of positive intensities on which (μ) and (S) hold. -/
theorem exists_window_mu_S {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ : β ≤ β₂) :
    ∃ c e : ℝ, 0 < c ∧ c < β ∧ (β : ℝ) < e ∧
      TendstoUniformlyOn (fun n (t : ℝ) => boxMuT L k n t.toNNReal (clockGeneratorTest φ))
        (fun t => labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k)
          (clockGeneratorTest φ)) atTop (Set.Ioo c e) ∧
      ∀ t ∈ Set.Ioo c e, Tendsto (fun n => boxMu L k φ n t.toNNReal) atTop
        (𝓝 (labelledPhasedClockH L t.toNNReal (F19.rescaledTorusFrequency 1 k) φ)) := by
  obtain ⟨β₃, h23, h3c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ₂
  have h23' : (β₂ : ℝ) < β₃ := by exact_mod_cast ENNReal.coe_lt_coe.mp h23
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hββ₂ : (β : ℝ) ≤ β₂ := by exact_mod_cast hβ
  refine ⟨(β : ℝ) / 2, ((β : ℝ) + β₃) / 2, by positivity, by linarith, by linarith, ?_⟩
  refine box_limits_mu_S h3c k φ hφ fun t ht => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  linarith [ht.2]

/-! ### Generic root terms

The root-term machinery of `Aux4` for an arbitrary contact family: a free-box family
`bC β D U b c` and a lattice family `lC β U b c`, uniformly bounded on `[0, β₂]`, with the box
family converging to the lattice family over the deleted sets and contacts inside any fixed
ball. The merger source, the attachment, domain-loss and internal terms are of this form. -/

/-- The pair functional of a contact family `C`. -/
noncomputable def gPair (C : Finset Site → Site → Site → ℂ) (ψ : ℕ → ℂ) :
    (Bond → Bool) → Finset Site → ℂ := fun η F =>
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist η b c) * C F b c

theorem gPair_shift (C C' : Finset Site → Site → Site → ℂ) (ψ : ℕ → ℂ) (r : Site)
    (hC : ∀ U b c, C' (U.image (· + r)) (b + r) (c + r) = C U b c)
    (η : Bond → Bool) (F : Finset Site) :
    gPair C' ψ (shiftConfig r η) (F.image (· + r)) = gPair C ψ η F := by
  simp only [gPair]
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pivotal_shift', hC]

theorem rootFunAt_gPair_shift (C C' : Finset Site → Site → Site → ℂ) (ψ : ℕ → ℂ) (r : Site)
    (hC : ∀ U b c, C' (U.image (· + r)) (b + r) (c + r) = C U b c) (η : Bond → Bool) :
    rootFunAt r (gPair C' ψ) (shiftConfig r η) = rootFun (gPair C ψ) η := by
  have hK : cluster (shiftConfig r η) r = (· + r) '' cluster η 0 := by
    simpa using cluster_shiftConfig r η 0
  by_cases hfin : (cluster η 0).Finite
  · obtain ⟨F, hF⟩ : ∃ F : Finset Site, cluster η 0 = (F : Set Site) :=
      ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
    have hK' : cluster (shiftConfig r η) r = ((F.image (· + r) : Finset Site) : Set Site) := by
      rw [hK, hF, Finset.coe_image]
    rw [rootFun_coe _ hF]
    simp only [rootFunAt, hK', finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast,
      Finset.card_image_of_injective _ (add_left_injective r), gPair_shift C C' ψ r hC]
  · have hinf : ¬ (cluster (shiftConfig r η) r).Finite := by
      rw [hK]
      exact fun h => hfin (h.of_finite_image (add_left_injective r).injOn)
    simp [rootFunAt, rootFun, finLift, hfin, hinf]

section generic

variable {L : ℕ} {β₂ : ℝ≥0} {ψ : ℕ → ℂ} {Bψ : ℝ} {K : ℝ}

theorem norm_gPair_le (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) {C : Finset Site → Site → Site → ℂ}
    (hC : ∀ U b c, ‖C U b c‖ ≤ K) (η : Bond → Bool) (F : Finset Site)
    (hF : cluster η 0 = (F : Set Site)) :
    ‖gPair C ψ η F‖ ≤ (Bψ * K) * (F.card ^ 2 + F.card) * F.card := by
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * C F b c)
    (C := Bψ * (F.card + 1) * K) fun b hb c _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_test_pivotal_le hψ hF hb c) (hC F b c)
        (norm_nonneg _) ((norm_nonneg _).trans (norm_test_pivotal_le hψ hF hb c))
  refine h.trans (le_of_eq ?_)
  ring

theorem enorm_gBox_le (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) {C : Finset Site → Site → Site → ℂ}
    (hC : ∀ U b c, ‖C U b c‖ ≤ K) (D : Finset Site) (ω : Bond → Bool) :
    ‖rootFun (gPair C ψ) (Auxiliary818.window D ω)‖ₑ ≤ ENNReal.ofReal (Bψ * K) * rootWeight ω :=
  (enorm_rootFun_le _ (norm_gPair_le hψ hC) _).trans
    (mul_le_mul_right (rootWeight_mono (Auxiliary818.window_le D ω)) _)

theorem enorm_gLat_le (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) {C : Finset Site → Site → Site → ℂ}
    (hC : ∀ U b c, ‖C U b c‖ ≤ K) (ω : Bond → Bool) :
    ‖rootFun (gPair C ψ) ω‖ₑ ≤ ENNReal.ofReal (Bψ * K) * rootWeight ω :=
  enorm_rootFun_le _ (norm_gPair_le hψ hC) ω

/-- **Agreement off the exit event**, for a general contact family. -/
theorem norm_gRoot_sub_le (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
    (C₁ C₂ : Finset Site → Site → Site → ℂ) (D F : Finset Site) (ω : Bond → Bool)
    (hK : cluster ω 0 = (F : Set Site)) (hFD : F ⊆ D) {ε : ℝ}
    (hc : ∀ b ∈ F, ∀ c ∈ F, ‖C₁ F b c - C₂ F b c‖ ≤ ε) :
    ‖rootFun (gPair C₁ ψ) (Auxiliary818.window D ω) - rootFun (gPair C₂ ψ) ω‖ ≤
      Bψ * ε * (F.card ^ 2 + F.card) := by
  have hsub : cluster ω 0 ⊆ (D : Set Site) := hK ▸ (by exact_mod_cast hFD)
  have hW : cluster (Auxiliary818.window D ω) 0 = (F : Set Site) := by
    rw [Auxiliary818.cluster_window_eq D ω 0 hsub, hK]
  refine norm_rootFun_sub_le _ _ hW hK ?_
  simp only [gPair, ← Finset.sum_sub_distrib]
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist ω b c) * (C₁ F b c - C₂ F b c))
    (C := Bψ * (F.card + 1) * ε) fun b hb c hc' => by
      rw [norm_mul]
      exact mul_le_mul (norm_test_pivotal_le hψ hK hb c) (hc b hb c hc') (norm_nonneg _)
        ((norm_nonneg _).trans (norm_test_pivotal_le hψ hK hb c))
  calc _ = ‖∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * (C₁ F b c - C₂ F b c)‖ := by
        congr 1
        refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
        have hb' : cluster ω b ⊆ (D : Set Site) := by
          rw [cluster_eq_of_mem (hK ▸ (by exact_mod_cast hb : b ∈ (F : Set Site)))]
          exact hsub
        rw [pivotalDist_window_eq' D ω b c hb', ← mul_sub]
    _ ≤ _ := h
    _ = _ := by ring

theorem integrable_gBox (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) {β : ℝ≥0} (hβ : β ≤ β₂)
    {C : Finset Site → Site → Site → ℂ} (hC : ∀ U b c, ‖C U b c‖ ≤ K) (D : Finset Site) :
    Integrable (fun ω => rootFun (gPair C ψ) (Auxiliary818.window D ω)) (percolationMeasure L β) := by
  refine ⟨(measurable_window_comp D _).aestronglyMeasurable, ?_⟩
  show ∫⁻ ω, ‖rootFun (gPair C ψ) (Auxiliary818.window D ω)‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => enorm_gBox_le hψ hC D ω)
    (lintegral_bound_lt_top hβ₂ hβ _)

theorem norm_gIntegral_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) {β : ℝ≥0} (hβ : β ≤ β₂) (G : (Bond → Bool) → ℂ)
    (hG : ∀ ω, ‖G ω‖ₑ ≤ ENNReal.ofReal (Bψ * K) * rootWeight ω) :
    ‖∫ ω, G ω ∂percolationMeasure L β‖ ≤ Bψ * K * (rootWeightBound L β₂).toReal := by
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  have hC : 0 ≤ Bψ * K := mul_nonneg hBψ hK0
  have h := norm_le_toReal_of_enorm_le (z := ∫ ω, G ω ∂percolationMeasure L β)
    (B := ENNReal.ofReal (Bψ * K) * rootWeightBound L β₂)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rootWeightBound_ne_top hβ₂))
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hG).trans (by
      rw [lintegral_const_mul _ measurable_rootWeight]
      exact mul_le_mul_right (lintegral_rootWeight_le L hβ) _)))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h

variable (bC : ℝ≥0 → Finset Site → Finset Site → Site → Site → ℂ)
  (lC : ℝ≥0 → Finset Site → Site → Site → ℂ)

theorem tendsto_gBox (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
    (hconv : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop,
      ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂, ‖bC β D U b c - lC β U b c‖ ≤ ε)
    {β : ℝ≥0} (hβ : β ≤ β₂) (ω : Bond → Bool) (hfin : (cluster ω 0).Finite) :
    Tendsto (fun D : Finset Site => rootFun (gPair (bC β D) ψ) (Auxiliary818.window D ω)) atTop
      (𝓝 (rootFun (gPair (lC β) ψ) ω)) := by
  obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
    ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set X : ℝ := Bψ * ((F.card : ℝ) ^ 2 + F.card)
  have hX : 0 ≤ X := by positivity
  have hδ : 0 < ε / (2 * (X + 1)) := by positivity
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((hconv F _ hδ).and (eventually_ge_atTop F))
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨hc, hFD⟩ := hD₀ D hD
  rw [dist_eq_norm]
  have h := norm_gRoot_sub_le hψ (bC β D) (lC β) D F ω hK hFD
    (fun b hb c hc' => hc F le_rfl b hb c hc' β hβ)
  have h2 := mul_div_two_mul_succ_le hX hε
  calc _ ≤ _ := h
    _ = X * (ε / (2 * (X + 1))) := by ring
    _ < ε := by linarith

theorem integrable_gLat (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1)) (hlC : ∀ β ≤ β₂, ∀ U b c, ‖lC β U b c‖ ≤ K)
    (hconv : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop,
      ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂, ‖bC β D U b c - lC β U b c‖ ≤ ε)
    {β : ℝ≥0} (hβ : β ≤ β₂) :
    Integrable (fun ω => rootFun (gPair (lC β) ψ) ω) (percolationMeasure L β) := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  have hm : AEStronglyMeasurable (fun ω => rootFun (gPair (lC β) ψ) ω)
      (percolationMeasure L β) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n ω => rootFun (gPair (bC β (Auxiliary818.boxSites n)) ψ)
        (Auxiliary818.window (Auxiliary818.boxSites n) ω))
      (fun n => (measurable_window_comp _ _).aestronglyMeasurable) ?_
    filter_upwards [ae_encard_cluster_ne_top hβc] with ω hω
    have hfin : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      exact hω (by rw [h]; rfl)
    exact (tendsto_gBox bC lC hψ hconv hβ ω hfin).comp tendsto_boxSites
  refine ⟨hm, ?_⟩
  show ∫⁻ ω, ‖rootFun (gPair (lC β) ψ) ω‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => enorm_gLat_le hψ (hlC β hβ) ω)
    (lintegral_bound_lt_top hβ₂ hβ _)

/-- **The generic root term converges**, uniformly on `[0, β₂]`, along finite windows. -/
theorem gRoot_tendsto (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
    (hbC : ∀ β ≤ β₂, ∀ D U b c, ‖bC β D U b c‖ ≤ K) (hlC : ∀ β ≤ β₂, ∀ U b c, ‖lC β U b c‖ ≤ K)
    (hconv : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop,
      ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂, ‖bC β D U b c - lC β U b c‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖∫ ω, rootFun (gPair (bC β D) ψ) (Auxiliary818.window D ω) ∂percolationMeasure L β -
        ∫ ω, rootFun (gPair (lC β) ψ) ω ∂percolationMeasure L β‖ ≤ ε := by
  set C := Bψ * K with hCdef
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  have hC : 0 ≤ C := mul_nonneg hBψ hK0
  set W := (rootWeightBound L β₂).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (2 * (Bψ * W + 1)) := by positivity
  have hη : 0 < ε / (2 * (4 * C + 1)) := by positivity
  obtain ⟨R₁, hR₁⟩ := uniform_exit hβ₂ 1 (ε := ENNReal.ofReal (ε / (2 * (4 * C + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨R₂, hR₂⟩ := uniform_exit hβ₂ 2 (ε := ENNReal.ofReal (ε / (2 * (4 * C + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  set R := max R₁ R₂
  filter_upwards [hconv (supBall 0 R) _ hδ, eventually_ge_atTop (supBall 0 R)]
    with D hc hD β hβ
  rw [← integral_sub (integrable_gBox hβ₂ hψ hβ (hbC β hβ D) D)
    (integrable_gLat bC lC hβ₂ hψ hlC hconv hβ)]
  refine (norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hε.le).le
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt (ω : Bond → Bool) :
      ‖rootFun (gPair (bC β D) ψ) (Auxiliary818.window D ω) - rootFun (gPair (lC β) ψ) ω‖ₑ ≤
        ENNReal.ofReal (Bψ * (ε / (2 * (Bψ * W + 1)))) * rootWeight ω +
          (exitSet 0 R).indicator (fun ω => ENNReal.ofReal (2 * C) * rootWeight ω) ω := by
    by_cases hex : ω ∈ exitSet 0 R
    · rw [Set.indicator_of_mem hex]
      refine le_add_left ?_
      calc _ ≤ _ := eNorm_sub_le
        _ ≤ ENNReal.ofReal C * rootWeight ω + ENNReal.ofReal C * rootWeight ω :=
          add_le_add (enorm_gBox_le hψ (hbC β hβ D) D ω) (enorm_gLat_le hψ (hlC β hβ) ω)
        _ = ENNReal.ofReal (2 * C) * rootWeight ω := by
          rw [two_mul, ENNReal.ofReal_add hC hC, add_mul]
    · rw [Set.indicator_of_notMem hex, add_zero]
      have hsub : cluster ω 0 ⊆ (supBall 0 R : Set Site) := cluster_subset_supBall hex
      have hfin : (cluster ω 0).Finite := (supBall 0 R).finite_toSet.subset hsub
      obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
        ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
      have hFB : F ⊆ supBall 0 R := by
        rw [← Finset.coe_subset, ← hK]
        exact hsub
      have h := norm_gRoot_sub_le hψ (bC β D) (lC β) D F ω hK (hFB.trans hD)
        (fun b hb c hc' => hc F hFB b (hFB hb) c (hFB hc') β hβ)
      rw [← ofReal_norm, rootWeight_coe hK, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_rootWeight.const_mul _),
    lintegral_const_mul _ measurable_rootWeight,
    lintegral_indicator (measurableSet_exitSet 0 R),
    lintegral_const_mul _ measurable_rootWeight]
  have h1 : ∫⁻ ω, rootWeight ω ∂percolationMeasure L β ≤ ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_toReal (rootWeightBound_ne_top hβ₂)]
    exact lintegral_rootWeight_le L hβ
  have h2 : ∫⁻ ω in exitSet 0 R, rootWeight ω ∂percolationMeasure L β ≤
      ENNReal.ofReal (2 * (ε / (2 * (4 * C + 1)))) := by
    rw [show (fun ω => rootWeight ω) = fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2 +
      ((cluster ω 0).encard : ℝ≥0∞) from rfl,
      lintegral_add_left ((measurable_encard_cluster 0).pow_const 2), two_mul,
      ENNReal.ofReal_add hη.le hη.le]
    refine add_le_add (hR₂ R (le_max_right _ _) β hβ 0) ?_
    simpa only [pow_one] using hR₁ R (le_max_left _ _) β hβ 0
  calc _ ≤ ENNReal.ofReal (Bψ * (ε / (2 * (Bψ * W + 1)))) * ENNReal.ofReal W +
        ENNReal.ofReal (2 * C) * ENNReal.ofReal (2 * (ε / (2 * (4 * C + 1)))) :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal (Bψ * W * (ε / (2 * (Bψ * W + 1))) +
          4 * C * (ε / (2 * (4 * C + 1)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_div_two_mul_succ_le (mul_nonneg hBψ hW0) hε
        have h4 := mul_div_two_mul_succ_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hε
        linarith

/-- **Generic box-to-lattice limit.** For a translation-invariant free-box contact family, the box
average of the root-anchored functionals over the roots of `Λ_n` converges to the lattice root
term, uniformly on `[0, β₂]`. -/
theorem gBox_average_tendsto (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
    (hbC : ∀ β ≤ β₂, ∀ D U b c, ‖bC β D U b c‖ ≤ K) (hlC : ∀ β ≤ β₂, ∀ U b c, ‖lC β U b c‖ ≤ K)
    (hconv : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop,
      ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂, ‖bC β D U b c - lC β U b c‖ ≤ ε)
    (hshift : ∀ β D U (r b c : Site),
      bC β (D.image (· + r)) (U.image (· + r)) (b + r) (c + r) = bC β D U b c) :
    TendstoUniformlyOn (fun n (β : ℝ≥0) => ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
        ∫ ω, rootFunAt r (gPair (bC β (boxSet n)) ψ) (Auxiliary818.window (boxSet n) ω)
          ∂percolationMeasure L β)
      (fun β => ∫ ω, rootFun (gPair (lC β) ψ) ω ∂percolationMeasure L β) atTop
      (Set.Iic β₂) := by
  have hsh (β : ℝ≥0) (D : Finset Site) (r : Site) :
      ∫ ω, rootFunAt r (gPair (bC β (D.image (· + r))) ψ) (Auxiliary818.window (D.image (· + r)) ω)
        ∂percolationMeasure L β =
        ∫ ω, rootFun (gPair (bC β D) ψ) (Auxiliary818.window D ω) ∂percolationMeasure L β := by
    rw [← (measurePreserving_shiftConfig L β r).integral_comp' (fun ω =>
      rootFunAt r (gPair (bC β (D.image (· + r))) ψ) (Auxiliary818.window (D.image (· + r)) ω))]
    simp only [window_shift]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      rootFunAt_gPair_shift (bC β D) (bC β (D.image (· + r))) ψ r
        (fun U b c => hshift β D U r b c) _)
  have hbox (n : ℕ) (β : ℝ≥0) (r : Site) :
      ∫ ω, rootFunAt r (gPair (bC β (boxSet n)) ψ) (Auxiliary818.window (boxSet n) ω)
        ∂percolationMeasure L β =
        ∫ ω, rootFun (gPair (bC β ((boxSet n).image (· - r))) ψ)
          (Auxiliary818.window ((boxSet n).image (· - r)) ω) ∂percolationMeasure L β := by
    have hS : boxSet n = ((boxSet n).image (· - r)).image (· + r) := by
      have hid : ((· + r) ∘ (· - r) : Site → Site) = id := funext fun x => sub_add_cancel x r
      rw [Finset.image_image, hid, Finset.image_id]
    conv_lhs => rw [hS]
    exact hsh β _ r
  set W := (rootWeightBound L β₂).toReal
  have hM : ∀ t ∈ Set.Iic β₂, ∀ D,
      ‖∫ ω, rootFun (gPair (bC t D) ψ) (Auxiliary818.window D ω) ∂percolationMeasure L t -
        ∫ ω, rootFun (gPair (lC t) ψ) ω ∂percolationMeasure L t‖ ≤ 2 * (Bψ * K * W) := by
    intro t ht D
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_gIntegral_le hβ₂ hK0 hψ ht _ (enorm_gBox_le hψ (hbC t ht D) D)
    have h2 := norm_gIntegral_le hβ₂ hK0 hψ ht _ (enorm_gLat_le hψ (hlC t ht))
    linarith
  have hfD : TendstoUniformlyOn
      (fun D t => ∫ ω, rootFun (gPair (bC t D) ψ) (Auxiliary818.window D ω) ∂percolationMeasure L t)
      (fun t => ∫ ω, rootFun (gPair (lC t) ψ) ω ∂percolationMeasure L t) atTop
      (Set.Iic β₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [gRoot_tendsto bC lC hβ₂ hK0 hψ hbC hlC hconv (half_pos hε)] with D hD t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact (hD t ht).trans_lt (half_lt_self hε)
  have h := uniform_box_average
    (fun t D => ∫ ω, rootFun (gPair (bC t D) ψ) (Auxiliary818.window D ω) ∂percolationMeasure L t)
    (fun t => ∫ ω, rootFun (gPair (lC t) ψ) ω ∂percolationMeasure L t) _ hM hfD
  refine h.congr (Eventually.of_forall fun n t _ => ?_)
  simp only [hbox]
  rfl

end generic

end Auxiliary2343
end Z6
