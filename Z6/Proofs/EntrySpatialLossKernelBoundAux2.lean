module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntrySpatialLossKernelBoundAux
import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux

/-!
# The exterior displacement deficit

Root averaging turns the tree bound into the exterior loss convolution.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1101

theorem p3 {α β γ : Type*} (f : α → β → γ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, f a b c = ∑' b, ∑' c, ∑' a, f a b c := by
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_comm

theorem sep3 (κ κ' : Site → ℝ≥0∞) (φ1 φ2 R : Site → Site → ℝ≥0∞) (H : Site → Site → Site → ℝ≥0∞) :
    ∑' x, ∑' y, ∑' u, κ x * κ' y * ∑' s, ∑' t, φ1 x s * φ2 y t * R s t * H u s t =
      ∑' s, ∑' t, R s t * ((∑' x, κ x * φ1 x s) * (∑' y, κ' y * φ2 y t) * ∑' u, H u s t) := by
  have e1 : ∀ x y u, κ x * κ' y * ∑' s, ∑' t, φ1 x s * φ2 y t * R s t * H u s t =
      ∑' s, ∑' t, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t) := by
    intro x y u
    simp_rw [ENNReal.tsum_mul_left]
  simp_rw [e1]
  calc ∑' x, ∑' y, ∑' u, ∑' s, ∑' t, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t)
      = ∑' x, ∑' y, ∑' s, ∑' t, ∑' u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t) :=
        tsum_congr fun x => tsum_congr fun y =>
          p3 (fun u s t => κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t))
    _ = ∑' x, ∑' s, ∑' t, ∑' y, ∑' u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t) :=
        tsum_congr fun x =>
          p3 (fun y s t => ∑' u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t))
    _ = ∑' s, ∑' t, ∑' x, ∑' y, ∑' u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t) :=
        p3 (fun x s t => ∑' y, ∑' u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t))
    _ = _ := by
        refine tsum_congr fun s => tsum_congr fun t => ?_
        have e2 : ∀ x y u, κ x * κ' y * (φ1 x s * φ2 y t * R s t * H u s t) =
            R s t * ((κ x * φ1 x s) * ((κ' y * φ2 y t) * H u s t)) := fun x y u => by ring
        simp_rw [e2, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring

/-! ### The exterior displacement deficit -/

theorem ofReal_tsum_le {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h]; simp

/-- The cluster function whose average is `lossQDisp` (the body of that definition). -/
private noncomputable def Qf (L : ℕ) (β : ℝ≥0) (z : Site) (A : Finset Site) : ℝ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
    attachWeight L A x * attachWeight L A y *
      ∑' u : Fin 6 → ℤ,
        ((twoPointOff L β A x u * twoPointOff L β A y (u + z)).toReal -
          (percolationMeasure L β {ω | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
            clusterOff A ω x ≠ clusterOff A ω y}).toReal)

private theorem lossQDisp_eq (L : ℕ) (β : ℝ≥0) (z : Site) :
    lossQDisp L β z = clusterAverageReal L β (finLift (Qf L β z)) := rfl

private theorem q_le_tree (L : ℕ) (β : ℝ≥0) (A : Finset Site) (z : Site) :
    ENNReal.ofReal (Qf L β z A) ≤
      ∑' x, ∑' y, ∑' u, (∑ a ∈ A, ENNReal.ofReal (interaction L (x - a))) *
        (∑ b ∈ A, ENNReal.ofReal (interaction L (y - b))) *
        ∑' s, ∑' t, twoPoint L β (s - x) * twoPoint L β (t - y) * twoPoint L β (t - s) *
          (twoPoint L β (u - s) * twoPoint L β (u + z - t)) := by
  have hw : ∀ x, ENNReal.ofReal (attachWeight L A x) =
      ∑ a ∈ A, ENNReal.ofReal (interaction L (x - a)) := fun x =>
    ENNReal.ofReal_sum_of_nonneg fun a _ => Bridge.interaction_nonneg L _
  have hw0 : ∀ x, 0 ≤ attachWeight L A x := attachWeight_nonneg L A
  have hd : ∀ x u y, ENNReal.ofReal (vertexDeficit L β A x u y (u + z)) ≤
      ∑' s, ∑' t, twoPoint L β (s - x) * twoPoint L β (t - y) * twoPoint L β (t - s) *
          (twoPoint L β (u - s) * twoPoint L β (u + z - t)) := fun x u y =>
    (deficit_le_tree L β A x u y (u + z)).trans (tsum_le_tsum fun s => tsum_le_tsum fun t => by
      apply le_of_eq; ring)
  unfold Qf
  simp only [Auxiliary47.displacement_term_eq_vertexDeficit]
  calc ENNReal.ofReal (∑' x : {x // x ∉ A}, ∑' y : {y // y ∉ A},
        attachWeight L A x * attachWeight L A y * ∑' u, vertexDeficit L β A x u y (u + z))
      ≤ ∑' x : {x // x ∉ A}, ENNReal.ofReal (∑' y : {y // y ∉ A},
        attachWeight L A x * attachWeight L A y * ∑' u, vertexDeficit L β A x u y (u + z)) :=
        ofReal_tsum_le _ fun x => tsum_nonneg fun y => mul_nonneg (mul_nonneg (hw0 _) (hw0 _))
          (tsum_nonneg fun u => Auxiliary47.vertexDeficit_nonneg L β A _ _ _ _)
    _ ≤ ∑' x : {x // x ∉ A}, ∑' y : {y // y ∉ A}, ENNReal.ofReal
        (attachWeight L A x * attachWeight L A y * ∑' u, vertexDeficit L β A x u y (u + z)) :=
        tsum_le_tsum fun x => ofReal_tsum_le _ fun y => mul_nonneg (mul_nonneg (hw0 _) (hw0 _))
          (tsum_nonneg fun u => Auxiliary47.vertexDeficit_nonneg L β A _ _ _ _)
    _ ≤ ∑' x : {x // x ∉ A}, ∑' y : {y // y ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ENNReal.ofReal (attachWeight L A y) *
        ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u + z)) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (hw0 _) (hw0 _)), ENNReal.ofReal_mul (hw0 _)]
        gcongr
        exact ofReal_tsum_le _ fun u => Auxiliary47.vertexDeficit_nonneg L β A _ _ _ _
    _ ≤ ∑' x, ∑' y, ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
        ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u + z)) := by
        refine (tsum_le_tsum fun x : {x // x ∉ A} => ?_).trans
          (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x => ∑' y, ENNReal.ofReal
            (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
              ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u + z))))
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective (fun y => ENNReal.ofReal
          (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
            ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u + z)))
    _ ≤ _ := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [← ENNReal.tsum_mul_left, hw, hw]
        refine tsum_le_tsum fun u => ?_
        gcongr
        exact hd x u y

theorem M_eq (L : ℕ) (β : ℝ≥0) (a s : Site) :
    ∑' x, ENNReal.ofReal (interaction L (x - a)) * twoPoint L β (s - x) =
      ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ twoPoint L β) (s - a) := by
  rw [conv_eq, ← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun r => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [show s - (r + a) = s - a - r by abel]

theorem tau2_eq (L : ℕ) (β : ℝ≥0) (s t z : Site) :
    ∑' u, twoPoint L β (u - s) * twoPoint L β (u + z - t) =
      (twoPoint L β ⋆ᵣ₊ twoPoint L β) (t - s - z) := by
  rw [conv_eq, ← (Equiv.addRight s).tsum_eq]
  refine tsum_congr fun r => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [show r + s + z - t = -(t - s - z - r) by abel, two_neg]
/-- The jump kernel as an extended nonnegative function. -/
noncomputable abbrev Jf (L : ℕ) : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)

/-- The kernel of the second loss, for the roots `a`, `b`. -/
noncomputable def Hq (L : ℕ) (β : ℝ≥0) (z a b : Site) : ℝ≥0∞ :=
  ∑' s, ∑' t, twoPoint L β (t - s) * ((Jf L ⋆ᵣ₊ twoPoint L β) (s - a) *
    (Jf L ⋆ᵣ₊ twoPoint L β) (t - b) * (twoPoint L β ⋆ᵣ₊ twoPoint L β) (t - s - z))

theorem tree_eq_Hq (L : ℕ) (β : ℝ≥0) (A : Finset Site) (z : Site) :
    ∑' x, ∑' y, ∑' u, (∑ a ∈ A, ENNReal.ofReal (interaction L (x - a))) *
        (∑ b ∈ A, ENNReal.ofReal (interaction L (y - b))) *
        ∑' s, ∑' t, twoPoint L β (s - x) * twoPoint L β (t - y) * twoPoint L β (t - s) *
          (twoPoint L β (u - s) * twoPoint L β (u + z - t)) =
    ∑ a ∈ A, ∑ b ∈ A, Hq L β z a b := by
  have step1 : ∀ x y u : Site, (∑ a ∈ A, ENNReal.ofReal (interaction L (x - a))) *
        (∑ b ∈ A, ENNReal.ofReal (interaction L (y - b))) *
        ∑' s, ∑' t, twoPoint L β (s - x) * twoPoint L β (t - y) * twoPoint L β (t - s) *
          (twoPoint L β (u - s) * twoPoint L β (u + z - t)) =
      ∑ a ∈ A, ∑ b ∈ A, ENNReal.ofReal (interaction L (x - a)) *
        ENNReal.ofReal (interaction L (y - b)) *
        ∑' s, ∑' t, twoPoint L β (s - x) * twoPoint L β (t - y) * twoPoint L β (t - s) *
          (twoPoint L β (u - s) * twoPoint L β (u + z - t)) := by
    intro x y u
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  simp_rw [step1]
  simp_rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sep3 (fun x => ENNReal.ofReal (interaction L (x - a)))
    (fun y => ENNReal.ofReal (interaction L (y - b))) (fun x s => twoPoint L β (s - x))
    (fun y t => twoPoint L β (t - y)) (fun s t => twoPoint L β (t - s))
    (fun u s t => twoPoint L β (u - s) * twoPoint L β (u + z - t))]
  unfold Hq
  refine tsum_congr fun s => tsum_congr fun t => ?_
  have h1 := M_eq L β a s
  have h2 := M_eq L β b t
  have h3 := tau2_eq L β s t z
  rw [h1, h2, h3]

theorem Hq_shift (L : ℕ) (β : ℝ≥0) (z a b c : Site) :
    Hq L β z (a + c) (b + c) = Hq L β z a b := by
  unfold Hq
  rw [← (Equiv.addRight c).tsum_eq]
  refine tsum_congr fun s => ?_
  rw [← (Equiv.addRight c).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]

/-- The transported root functional of the second loss. -/
noncomputable def Fq (L : ℕ) (β : ℝ≥0) (z : Site) (p : Set Site × Site) : ℝ≥0∞ :=
  (p.1.encard : ℝ≥0∞)⁻¹ * ∑' b, p.1.indicator (Hq L β z p.2) b

theorem Fq_shift (L : ℕ) (β : ℝ≥0) (z : Site) (A : Set Site) (w x : Site) :
    Fq L β z ((· + x) '' A, w + x) = Fq L β z (A, w) := by
  unfold Fq
  simp only
  rw [(add_left_injective x).encard_image A]
  congr 1
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun b => ?_
  simp only [Equiv.coe_addRight, Set.indicator_apply, Hq_shift]
  have : b + x ∈ (· + x) '' A ↔ b ∈ A := by
    constructor
    · rintro ⟨c, hc, h⟩
      rw [add_left_injective x h] at hc; exact hc
    · intro h; exact ⟨b, h, rfl⟩
  simp only [this]

theorem q_transport {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    ∫⁻ ω, ∑' w : cluster ω 0, Fq L β z (cluster ω 0, w) ∂percolationMeasure L β =
      ∑' b, Hq L β z 0 b * twoPoint L β b := by
  rw [lintegral_tsum_cluster_of_invariant hβ (Fq L β z) (Fq_shift L β z)]
  have h1 : ∀ᵐ ω ∂percolationMeasure L β, ((cluster ω 0).encard : ℝ≥0∞) * Fq L β z (cluster ω 0, 0)
      = ∑' b, (cluster ω 0).indicator (Hq L β z 0) b := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    unfold Fq
    simp only
    rw [← mul_assoc, ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω,
      one_mul]
  rw [lintegral_congr_ae h1]
  have h2 : ∀ ω : Bond → Bool, ∑' b, (cluster ω 0).indicator (Hq L β z 0) b =
      ∑' b, Set.indicator {ω' : Bond → Bool | b ∈ cluster ω' 0} (fun _ => Hq L β z 0 b) ω := by
    intro ω
    refine tsum_congr fun b => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h2]
  rw [lintegral_tsum fun b => (measurable_const.indicator
    (measurableSet_mem_cluster b)).aemeasurable]
  refine tsum_congr fun b => ?_
  rw [lintegral_indicator_const (measurableSet_mem_cluster b), twoPoint]

private theorem Qf_pt (L : ℕ) (β : ℝ≥0) (z : Site) (K : Set Site) (hK : K.Finite) :
    ENNReal.ofReal (finLift (Qf L β z) K / ((K.encard : ℝ≥0∞).toReal)) ≤
      ∑' w : K, Fq L β z (K, w) := by
  obtain ⟨A, rfl⟩ : ∃ A : Finset Site, K = (A : Set Site) := ⟨hK.toFinset, hK.coe_toFinset.symm⟩
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
  have hR : ∑' w : (A : Set Site), Fq L β z ((A : Set Site), w) =
      ((A.card : ℕ∞) : ℝ≥0∞)⁻¹ * ∑ w ∈ A, ∑ b ∈ A, Hq L β z w b := by
    unfold Fq
    simp only [Set.encard_coe_eq_coe_finsetCard]
    rw [ENNReal.tsum_mul_left, Finset.tsum_subtype' A (fun w => ∑' b, (A : Set Site).indicator
      (Hq L β z w) b)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← tsum_subtype (A : Set Site) (Hq L β z w), Finset.tsum_subtype' A (Hq L β z w)]
  rw [hR]
  have hcast : (((A.card : ℕ∞) : ℝ≥0∞)) = (A.card : ℝ≥0∞) := rfl
  rw [hcast, ENNReal.toReal_natCast]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp
  · have hc : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc,
      ENNReal.ofReal_natCast, mul_comm]
    gcongr
    exact (q_le_tree L β A z).trans (tree_eq_Hq L β A z).le

theorem int_le_toReal_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  by_cases hf : Integrable f μ
  · have h1 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ :=
      integral_mono hf (hf.pos_part) fun x => le_max_left _ _
    refine h1.trans (le_of_eq ?_)
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (f x) 0)
      (Filter.Eventually.of_forall fun x => le_max_right _ _)
      (hf.1.aemeasurable.max aemeasurable_const).aestronglyMeasurable]
    congr 2
    funext x
    rw [ENNReal.ofReal_max]; simp
  · rw [integral_undef hf]; exact ENNReal.toReal_nonneg

theorem lossQDisp_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site)
    (hX : ∑' b, Hq L β z 0 b * twoPoint L β b ≠ ⊤) :
    lossQDisp L β z ≤ (∑' b, Hq L β z 0 b * twoPoint L β b).toReal := by
  rw [lossQDisp_eq]
  unfold clusterAverageReal
  refine (int_le_toReal_lintegral _ _).trans (ENNReal.toReal_mono hX ?_)
  rw [← q_transport hβ z]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  refine Qf_pt L β z _ ?_
  by_contra h
  exact hω (by rw [Set.Infinite.encard_eq (Set.not_finite.1 h)]; simp)

theorem sym_conv {f g : Site → ℝ≥0∞} (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (x : Site) : (f ⋆ᵣ₊ g) (-x) = (f ⋆ᵣ₊ g) x := by
  rw [conv_eq, conv_eq, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.neg_apply, hf]
  rw [show -x - -y = -(x - y) by abel, hg]

local instance : Std.Commutative (α := Site → ℝ≥0∞) (· ⋆ᵣ₊ ·) := ⟨conv_comm⟩
local instance : Std.Associative (α := Site → ℝ≥0∞) (· ⋆ᵣ₊ ·) := ⟨conv_assoc⟩

theorem X_eq (L : ℕ) (β : ℝ≥0) (z : Site) :
    ∑' b, Hq L β z 0 b * twoPoint L β b =
      ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (fun y => twoPoint L β y *
        ((((Jf L ⋆ᵣ₊ Jf L) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) y)))) z := by
  set J := Jf L with hJ
  set τ := twoPoint L β with hτ
  have sJ : ∀ x, J (-x) = J x := fun x => by simp [hJ, Jf, Bridge.interaction_neg]
  have sτ : ∀ x, τ (-x) = τ x := fun x => by simp [hτ, two_neg]
  have sτ2 : ∀ x, (τ ⋆ᵣ₊ τ) (-x) = (τ ⋆ᵣ₊ τ) x := sym_conv sτ sτ
  have sM : ∀ x, (J ⋆ᵣ₊ τ) (-x) = (J ⋆ᵣ₊ τ) x := sym_conv sJ sτ
  have sK : ∀ x, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) (-x) = (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) x := sym_conv sJ sτ2
  have sMK : ∀ x, ((J ⋆ᵣ₊ τ) ⋆ᵣ₊ (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) (-x) =
      ((J ⋆ᵣ₊ τ) ⋆ᵣ₊ (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) x := sym_conv sM sK
  have hK : τ ⋆ᵣ₊ (J ⋆ᵣ₊ τ) = J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) := by ac_rfl
  have hMK : (J ⋆ᵣ₊ τ) ⋆ᵣ₊ (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) = (J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) := by ac_rfl
  set M := J ⋆ᵣ₊ τ with hM
  set τ2 := τ ⋆ᵣ₊ τ with hτ2
  set K2 := J ⋆ᵣ₊ τ2 with hK2
  calc ∑' b, Hq L β z 0 b * τ b
      = ∑' b, ∑' s, ∑' t, τ b * (τ (t - s) * (M (s - 0) * M (t - b) * τ2 (t - s - z))) := by
        refine tsum_congr fun b => ?_
        unfold Hq
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun s => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun t => ?_
        ring
    _ = ∑' s, ∑' t, ∑' b, τ b * (τ (t - s) * (M (s - 0) * M (t - b) * τ2 (t - s - z))) :=
        p3 _
    _ = ∑' s, ∑' t, τ (t - s) * (M s * τ2 (t - s - z) * K2 t) := by
        refine tsum_congr fun s => tsum_congr fun t => ?_
        have e : ∀ b, τ b * (τ (t - s) * (M (s - 0) * M (t - b) * τ2 (t - s - z))) =
            (τ (t - s) * M s * τ2 (t - s - z)) * (τ b * M (t - b)) := fun b => by
          rw [sub_zero]; ring
        simp_rw [e, ENNReal.tsum_mul_left]
        have : ∑' b, τ b * M (t - b) = K2 t := by rw [← conv_eq, hK]
        rw [this]; ring
    _ = ∑' s, ∑' d, τ d * (M s * τ2 (d - z) * K2 (s + d)) := by
        refine tsum_congr fun s => ?_
        rw [← (Equiv.addLeft s).tsum_eq]
        refine tsum_congr fun d => ?_
        simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    _ = ∑' d, ∑' s, τ d * (M s * τ2 (d - z) * K2 (s + d)) := tsum_comm
    _ = ∑' d, τ d * τ2 (d - z) * ((M ⋆ᵣ₊ K2) d) := by
        refine tsum_congr fun d => ?_
        rw [← sMK d, conv_eq]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        have : K2 (-d - s) = K2 (s + d) := by
          rw [← sK, show -(-d - s) = s + d by abel]
        rw [this]; ring
    _ = _ := by
        symm
        rw [conv_eq, ← (Equiv.subLeft z).tsum_eq]
        refine tsum_congr fun d => ?_
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
        rw [show z - d = -(d - z) by abel, sτ2, ← hMK]
        ring

end Auxiliary1101

end Z6
