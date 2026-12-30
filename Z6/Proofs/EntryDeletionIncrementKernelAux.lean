module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.EntryPairEnergyTreeBound
import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.TwoPoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.PivotalShortStretchBoundAux
import PercLib.Percolation.Bond.ConnectionKernelSingleton
import Z6.Bridge.Law
import Z6.Foundations.Rerooting
import TauCeti.Analysis.Fourier.Monomial

/-!
# Weighted loss of a pair of marks under deletion

Contract the three possible arms of the BK estimate before summing over the boundary and the
deleted vertices.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary468

abbrev Site := Fin 6 → ℤ
abbrev Shape := Set Site → ℂ
abbrev Config := Bond → Bool

noncomputable def mass (A : Set Site) := ((A.encard : ℝ≥0∞).toReal : ℂ)
noncomputable def lift (f : Shape) (A : Set Site) := mass A * f A

variable (L : ℕ) (β : ℝ≥0) (b : Site → ℝ≥0∞)

noncomputable def loss (u : Site) :=
  susceptibility L β * contractedPairKernel L β b 0 * twoPoint L β u +
    2 * (twoPoint L β ⋆ᵣ₊ (fun w => twoPoint L β w * contractedPairKernel L β b w)) u

noncomputable def inc (B C : Finset Site) :=
  ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)

theorem pair_contract (a c : Site) :
    (∑' p : Site × Site, b (p.2 - p.1) * (twoPoint L β (a - p.1) *
      twoPoint L β (c - p.2))) = contractedPairKernel L β b (c - a) := by
  rw [tsum_prod (f := fun x y => b (y - x) * (twoPoint L β (a - x) * twoPoint L β (c - y)))]
  simp_rw [mul_left_comm (b _) (twoPoint L β (a - _)), ENNReal.tsum_mul_left,
    Auxiliary467.q_inner]
  rw [Auxiliary467.t_eq]
  refine Eq.trans (tsum_congr fun x => ?_)
    ((Equiv.subLeft c).tsum_eq fun u => Auxiliary467.q L β b u * twoPoint L β (c - a - u))
  simp only [Equiv.subLeft_apply]
  rw [show c - a - (c - x) = x - a by abel, Auxiliary13.twoPoint_sub_comm L β a x, mul_comm]

theorem tri (v x y : Site) :
    percolationMeasure L β {ω | x ∈ cluster ω v ∧ y ∈ cluster ω v} ≤
      ∑' a, twoPoint L β (a - v) * twoPoint L β (a - x) * twoPoint L β (a - y) := by
  have he : closeAt ∅ = id := by ext ω e; simp [closeAt]
  simpa only [he, id_eq] using Auxiliary13.three_point L β ∅ v x y

theorem root_bound (v w : Site) :
    (∑' p : Site × Site, b (p.2 - p.1) * (twoPoint L β (w - v) *
      percolationMeasure L β {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w})) ≤
    susceptibility L β * contractedPairKernel L β b 0 * twoPoint L β (w - v) := by
  calc
    _ ≤ ∑' p : Site × Site, ∑' a, (twoPoint L β (a - w) * twoPoint L β (w - v)) *
          (b (p.2 - p.1) * (twoPoint L β (a - p.1) * twoPoint L β (a - p.2))) := by
      refine tsum_le_tsum fun p => ?_
      refine (mul_le_mul_right (mul_le_mul_right (tri L β w p.1 p.2) _) _).trans_eq ?_
      simp only [← ENNReal.tsum_mul_left]
      exact tsum_congr fun a => by ring
    _ = _ := by
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, pair_contract, sub_self, ENNReal.tsum_mul_right,
        Auxiliary467.tsum_sub_right]
      ring

theorem arm_bound (v w : Site) :
    (∑' p : Site × Site, b (p.2 - p.1) *
      (percolationMeasure L β {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} *
        twoPoint L β (p.2 - w))) ≤
    (twoPoint L β ⋆ᵣ₊ (fun u => twoPoint L β u * contractedPairKernel L β b u)) (w - v) := by
  calc
    _ ≤ ∑' p : Site × Site, ∑' a, (twoPoint L β (a - v) * twoPoint L β (w - a)) *
        (b (p.2 - p.1) * (twoPoint L β (a - p.1) * twoPoint L β (w - p.2))) := by
      refine tsum_le_tsum fun p => ?_
      refine (mul_le_mul_right (mul_le_mul_left (tri L β v w p.1) _) _).trans_eq ?_
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [Auxiliary13.twoPoint_sub_comm L β a w, Auxiliary13.twoPoint_sub_comm L β p.2 w]
      ring
    _ = _ := by
      rw [tsum_comm, Auxiliary467.conv_eq]
      simp only [ENNReal.tsum_mul_left, pair_contract]
      refine Eq.trans (tsum_congr fun a => ?_)
        ((Equiv.subRight v).tsum_eq fun u =>
          twoPoint L β u * (twoPoint L β (w - v - u) * contractedPairKernel L β b (w - v - u)))
      simp only [Equiv.subRight_apply, show w - v - (a - v) = w - a by abel, mul_assoc]

def pairEv (U : Finset Site) (v : Site) (p : Site × Site) : Set Config :=
  {η | p.1 ∈ clusterOff U η v ∧ p.2 ∈ clusterOff U η v}

theorem meas_pair (U : Finset Site) (v : Site) (p : Site × Site) :
    MeasurableSet (pairEv U v p) :=
  (Auxiliary257.measurableSet_mem_clusterOff U v p.1).inter (Auxiliary257.measurableSet_mem_clusterOff U v p.2)

theorem lost_bound (hb : ∀ z, b (-z) = b z) (U C : Finset Site) (v : Site) :
    (∑' p : Site × Site, b (p.2 - p.1) *
      percolationMeasure L β (pairEv U v p \ pairEv (U ∪ C) v p)) ≤
      ∑ w ∈ C, loss L β b (w - v) := by
  by_cases hv : v ∈ U
  · have he (p) : pairEv U v p = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1.1 hv
    simp [he]
  let μ := percolationMeasure L β
  let r (w : Site) (p : Site × Site) := twoPoint L β (w - v) *
    μ {η | p.1 ∈ cluster η w ∧ p.2 ∈ cluster η w}
  let a (w : Site) (p : Site × Site) :=
    μ {η | w ∈ cluster η v ∧ p.1 ∈ cluster η v} * twoPoint L β (p.2 - w)
  calc
    _ ≤ ∑' p : Site × Site, ∑ w ∈ C, b (p.2 - p.1) *
          (r w p + a w p.swap + a w p) := by
      refine tsum_le_tsum fun p => ?_
      have hsub : pairEv (U ∪ C) v p ⊆ pairEv U v p := fun η h =>
        let h' := Auxiliary227.clusterOff_mono (Finset.subset_union_left (s₂ := C) (s₁ := U)) η v
        ⟨h' h.1, h' h.2⟩
      rw [measure_sdiff hsub (meas_pair _ _ _).nullMeasurableSet (measure_ne_top _ _),
        ← Finset.mul_sum]
      exact mul_le_mul_right (tsub_le_iff_right.mpr (by
        rw [add_comm]
        exact Auxiliary474.pair_lost_le L β U C v hv p)) _
    _ ≤ _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_le_sum fun w _ => ?_
      have hs : (∑' p : Site × Site, b (p.2 - p.1) * a w p.swap) =
          ∑' p : Site × Site, b (p.2 - p.1) * a w p := by
        refine Eq.trans (tsum_congr fun p => ?_)
          ((Equiv.prodComm Site Site).tsum_eq fun p => b (p.2 - p.1) * a w p)
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        rw [← hb (p.2 - p.1), neg_sub]
      simp only [mul_add, tsum_add, hs, loss, two_mul, ← add_assoc]
      exact add_le_add (add_le_add (root_bound L β b v w) (arm_bound L β b v w))
        (arm_bound L β b v w)

variable {L β b} {f : Shape}

theorem deletion_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : ∀ z, b (-z) = b z)
    (hinc : ∀ B C : Finset Site, B ⊆ C → ‖lift f C - lift f B‖ₑ ≤ inc b B C)
    (U C : Finset Site) (v : Site) :
    ‖∫ ω, lift f (clusterOff U ω v) - lift f (clusterOff (U ∪ C) ω v)
        ∂percolationMeasure L β‖ₑ ≤ ∑ w ∈ C, loss L β b (w - v) := by
  classical
  let E := fun p => pairEv U v p \ pairEv (U ∪ C) v p
  have hm (p) : MeasurableSet (E p) := (meas_pair _ _ _).diff (meas_pair _ _ _)
  let T (p : Site × Site) (ω : Config) := (E p).indicator (fun _ => b (p.2 - p.1)) ω
  have ht (p : Site × Site) : Measurable (T p) := measurable_const.indicator (hm p)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ ω, ∑' p, T p ω ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      have hsub := Auxiliary227.clusterOff_mono (show U ⊆ U ∪ C from Finset.subset_union_left) ω v
      have hfin := (hω v).subset (show clusterOff U ω v ⊆ cluster ω v from
        fun _ h => Auxiliary13.mem_cluster_of_closeAt h.2)
      obtain ⟨B, hB⟩ := (hfin.subset hsub).exists_finset_coe
      obtain ⟨A, hA⟩ := hfin.exists_finset_coe
      have hBA : B ⊆ A := Finset.coe_subset.mp (by rw [hB, hA]; exact hsub)
      rw [← hB, ← hA]
      refine (hinc B A hBA).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun p => T p ω) fun p hp => ?_)
        (sum_le_tsum _)
      have he : ω ∈ E p := by
        simpa only [E, pairEv, Set.mem_sdiff, Set.mem_ofPred_eq, ← hB, ← hA,
          Finset.mem_coe, Finset.mem_sdiff, Finset.mem_product] using hp
      simp [T, he]
    _ ≤ _ := by
      rw [lintegral_tsum fun p => (ht p).aemeasurable]
      refine le_trans (le_of_eq (tsum_congr fun p => ?_)) (lost_bound L β b hb U C v)
      simp [T, lintegral_indicator (hm p), E]

noncomputable def boundary (L : ℕ) (x : Site) (g : Site → ℂ) :=
  ∑' y, (interaction L (y - x) : ℂ) * g y

theorem jsum (L : ℕ) (x : Site) (g : Site → ℂ) :
    Summable fun y => (interaction L (y - x) : ℂ) * g y := by
  refine summable_of_ne_finset_zero (s := (Auxiliary710.interaction_support_finite L x).toFinset)
    fun y hy => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hy
  simp [hy]

theorem boundary_sum (L : ℕ) (A : Finset Site) (g : Site → ℂ) :
    Summable (fun y => (attachWeight L A y : ℂ) * g y) ∧
    (∑' y, (attachWeight L A y : ℂ) * g y) = ∑ x ∈ A, boundary L x g := by
  simp only [attachWeight, Complex.ofReal_sum, Finset.sum_mul, boundary]
  exact ⟨summable_sum fun x _ => jsum L x g, Summable.tsum_finsetSum fun x _ => jsum L x g⟩

theorem boundary_sub (L : ℕ) (x : Site) (g h : Site → ℂ) :
    boundary L x g - boundary L x h = boundary L x (fun y => g y - h y) := by
  simp only [boundary, mul_sub, (jsum L x g).tsum_sub (jsum L x h)]

theorem boundary_le (x : Site) (g : Site → ℂ) (C : Finset Site) (k : Site → ℝ≥0∞)
    (hg : ∀ y, ‖g y‖ₑ ≤ ∑ w ∈ C, k (w - y)) :
    ‖boundary L x g‖ₑ ≤
      ∑ w ∈ C, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ k) (w - x) := by
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  calc
    _ ≤ ∑' y, ∑ w ∈ C, ENNReal.ofReal (interaction L (y - x)) * k (w - y) := by
      refine tsum_le_tsum fun y => ?_
      rw [← Finset.mul_sum, eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_real,
        ← eNorm_eq_nnNorm, Real.eNorm_of_nonneg (Bridge.interaction_nonneg L _)]
      exact mul_le_mul_right (hg y) _
    _ = _ := by
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Auxiliary467.conv_eq]
      refine Eq.trans (tsum_congr fun y => ?_)
        ((Equiv.subRight x).tsum_eq fun z => ENNReal.ofReal (interaction L z) * k (w - x - z))
      simp only [Equiv.subRight_apply, show w - x - (y - x) = w - y by abel]

noncomputable def off (L : ℕ) (β : ℝ≥0) (f : Shape) (U : Finset Site) (y : Site) :=
  ∫ ω, lift f (clusterOff U ω y) ∂percolationMeasure L β

noncomputable def delta (L : ℕ) (β : ℝ≥0) (f : Shape) (A : Finset Site) (y : Site) :=
  off L β f ∅ y - off L β f A y

theorem split_inc (k : Site → ℝ≥0∞) (B C : Finset Site) (h : B ⊆ C) :
    inc k B C = (∑ x ∈ C \ B, ∑ w ∈ C, k (w - x)) +
      ∑ x ∈ B, ∑ w ∈ C \ B, k (w - x) := by
  have he : (C ×ˢ C) \ (B ×ˢ B) = ((C \ B) ×ˢ C) ∪ (B ×ˢ (C \ B)) := by
    ext ⟨x, w⟩
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union]
    have := @h x
    tauto
  have hd : Disjoint ((C \ B) ×ˢ C) (B ×ˢ (C \ B)) := by
    refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h₁).1).2 (Finset.mem_product.mp h₂).1
  rw [inc, he, Finset.sum_union hd, Finset.sum_product, Finset.sum_product]

theorem delta_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : ∀ z, b (-z) = b z)
    (hinc : ∀ B C : Finset Site, B ⊆ C → ‖lift f C - lift f B‖ₑ ≤ inc b B C)
    (hi : ∀ A y, Integrable (fun ω => lift f (clusterOff A ω y)) (percolationMeasure L β))
    (B C : Finset Site) (h : B ⊆ C) :
    ‖(∑ x ∈ C, boundary L x (delta L β f C)) - ∑ x ∈ B, boundary L x (delta L β f B)‖ₑ ≤
      inc ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ loss L β b) B C := by
  have hd (U D : Finset Site) (v : Site) :
      ‖off L β f U v - off L β f (U ∪ D) v‖ₑ ≤ ∑ w ∈ D, loss L β b (w - v) := by
    rw [off, off, ← integral_sub (hi U v) (hi _ v)]
    exact deletion_bound hβ hb hinc U D v
  rw [← Finset.sum_sdiff h (f := fun x => boundary L x (delta L β f C)),
    add_sub_assoc, ← Finset.sum_sub_distrib, split_inc _ B C h]
  refine (eNorm_add_le _ _).trans (add_le_add
    (eNorm_sum_le _ _ |>.trans (Finset.sum_le_sum fun x _ => ?_))
    (eNorm_sum_le _ _ |>.trans (Finset.sum_le_sum fun x _ => ?_)))
  · exact boundary_le x _ C _ fun y => by simpa only [delta, Finset.empty_union] using hd ∅ C y
  · rw [boundary_sub]
    refine boundary_le x _ (C \ B) _ fun y => ?_
    simp only [delta, sub_sub_sub_cancel_left]
    simpa only [Finset.union_sdiff_of_subset h] using hd B (C \ B) y

variable {θ : UnitAddTorus (Fin 6)}

theorem mass_coe (A : Finset Site) : mass A = A.card := by
  simp [mass]

theorem mass_inf {A : Set Site} (hA : ¬ A.Finite) : mass A = 0 := by
  simp [mass, Auxiliary257.encard_toReal_of_infinite hA]

theorem mass_norm {A : Set Site} (hA : A.Finite) : ‖mass A‖ₑ = (A.encard : ℝ≥0∞) := by
  obtain ⟨B, rfl⟩ := hA.exists_finset_coe
  simp [mass_coe, ← ofReal_norm]

theorem lift_cov (hf : IsCovariant θ f) (A : Set Site) (x : Site) :
    lift f ((· + x) '' A) = mFourier x θ * lift f A := by
  have eq (B : Set Site) : lift f B = mass B * Auxiliary257.fFin f B := by
    by_cases h : B.Finite
    · rw [lift, Auxiliary257.fFin_of_finite h]
    · simp [lift, mass_inf h]
  rw [eq, eq, Auxiliary257.fFin_cov hf, mass, mass, (add_left_injective x).encard_image]
  ring

theorem measurable_lift (f : Shape) (x : Site) :
    Measurable fun ω => lift f (cluster ω x) := by
  classical
  have h (A : Set Site) (ha : ¬ A.Finite) : lift f A = 0 := by simp [lift, mass_inf ha]
  simpa only [ite_true] using Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if A = B then lift f A else 0)
    (fun A _ ha => by simp [h A ha]) (fun A B hb => by
      split
      · subst A; exact h B hb
      · rfl) x x

theorem empty_off (ω : Config) (v : Site) : clusterOff ∅ ω v = cluster ω v := by
  rw [clusterOff_of_notMem (Finset.notMem_empty _), show closeAt ∅ ω = ω by ext e; simp [closeAt]]

theorem chi_ne (L : ℕ) (β : ℝ≥0) : susceptibility L β ≠ 0 :=
  (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

theorem full_int (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ)
    (y : Site) : Integrable (fun ω => lift f (cluster ω y)) (percolationMeasure L β) := by
  refine ⟨(measurable_lift f y).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← zero_add y, lintegral_cluster_add L β 0 y (fun K => ‖lift f K‖ₑ)]
  have hsq := ENNReal.mul_lt_top hf.2 (susceptibility_lt_top hβ)
  unfold volumeBiased at hsq
  rw [ENNReal.div_mul_cancel (chi_ne L β) (susceptibility_lt_top hβ).ne] at hsq
  have hm : Measurable fun ω : Config => ((cluster ω 0).encard : ℝ≥0∞) :=
    Auxiliary474.measurable_encard_at 0
  refine lt_of_le_of_lt ?_ ((lintegral_add_left hm _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨susceptibility_lt_top hβ, hsq⟩))
  refine lintegral_mono_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω h => ?_)
  rw [lift_cov hf.1, eNorm_mul, ← ofReal_norm, Auxiliary257.norm_mFourier_eq_one,
    ENNReal.ofReal_one, one_mul, lift, eNorm_mul, mass_norm h,
    ← mul_one_add]
  refine mul_le_mul_right ?_ _
  exact (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans
    (by simpa only [one_mul, one_pow, eNorm_eq_nnNorm] using Auxiliary257.two_mul_le_sq_add 1 ‖f (cluster ω 0)‖ₑ)

-- The singleton argument from Z6.Evolution.PhiBounds, without normalizing the row sum.
theorem singleton_pos (L : ℕ) (β : ℝ≥0) (x : Site) :
    percolationMeasure L β {ω | cluster ω x = ↑({x} : Finset Site)} ≠ 0 := by
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β
  let J := fun e => (Bridge.boxKernel L e : ℝ)
  have hs : Summable fun y : {y : Site // y ≠ x} => J s(x, y.1) :=
    (Bridge.boxKernel_summable L x).subtype _
  have h := PercLib.Percolation.Bond.exp_neg_mul_le_law_cluster_eq_singleton q β.coe_nonneg
    J (fun _ => NNReal.coe_nonneg _) (fun _ _ _ => by simp [q, J,
      PercLib.Percolation.Bond.intensityProfile, neg_mul]) x hs le_rfl
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply
    Bridge.measurable_toBondConfig (measurableSet_cluster_eq x _)]
  have h' := ENNReal.toReal_pos_iff.mp ((Real.exp_pos _).trans_le h)
  simpa only [Finset.coe_singleton, Set.preimage_ofPred_eq, Bridge.cluster_toBondConfig, q]
    using h'.1.ne'

theorem close_singleton {x : Site} {ω : Config} (hω : cluster ω x = ↑({x} : Finset Site)) :
    closeAt {x} ω = ω := by
  funext e
  unfold closeAt
  split
  · next h =>
      obtain ⟨a, ha, he⟩ := h
      have hx : x ∈ e.1 := (Finset.mem_singleton.mp ha) ▸ he
      obtain ⟨e, hd⟩ := e
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
      by_contra h
      have hne := Sym2.mk_isDiag_iff.not.mp hd
      have hy : y ∈ cluster ω x :=
        Relation.ReflTransGen.single ⟨hne, by simpa using Ne.symm h⟩
      rw [hω] at hy
      exact hne (Finset.mem_singleton.mp hy).symm
  · rfl

theorem close_integrable (g : Config → ℂ) (hg : Measurable g)
    (hi : Integrable g (percolationMeasure L β)) (A : Finset Site) :
    Integrable (fun ω => g (closeAt A ω)) (percolationMeasure L β) := by
  induction A using Finset.induction_on with
  | empty =>
    simpa only [show closeAt ∅ = id by ext ω e; simp [closeAt], id_eq] using hi
  | @insert x A _ ih =>
    simp only [← Finset.singleton_union, Auxiliary108.closeAt_union]
    refine ⟨((hg.comp (measurable_closeAt A)).comp (measurable_closeAt {x})).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral, lt_top_iff_ne_top]
    intro h
    have he := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β {x} x
      (fun _ hE => cluster_conditioning_indep L β {x} x hE)
      (fun ω => ‖g (closeAt A ω)‖ₑ) (hg.comp (measurable_closeAt A)).eNorm
    rw [h, ENNReal.top_mul (singleton_pos L β x)] at he
    refine (ne_top_of_le_ne_top ih.hasFiniteIntegral.ne (lintegral_mono ?_)) he
    intro ω
    by_cases hx : cluster ω x = ↑({x} : Finset Site)
    · simp [hx, close_singleton hx]
    · dsimp only
      rw [Set.indicator_of_notMem (show ω ∉ {ω | cluster ω x = ↑({x} : Finset Site)} from hx), mul_zero]
      exact bot_le

theorem off_int (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ)
    (A : Finset Site) (y : Site) :
    Integrable (fun ω => lift f (clusterOff A ω y)) (percolationMeasure L β) := by
  by_cases hy : y ∈ A
  · simp only [clusterOff_of_mem hy]
    exact integrable_const _
  · simp only [clusterOff_of_notMem hy]
    exact close_integrable _ (measurable_lift f y) (full_int hβ hf y) A

theorem mass_mark (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    mass A * fourierMark θ A = ∑ x ∈ A, mFourier x θ := by
  change mass A * ((mass A)⁻¹ * ∑' x : (A : Set Site), mFourier x.val θ) = _
  rw [Finset.tsum_subtype' A (fun x => mFourier x θ), mass_coe]
  by_cases h : A.card = 0
  · simp [Finset.card_eq_zero.mp h]
  · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h)]

theorem full_mean (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    (∫ ω, lift f (cluster ω 0) ∂percolationMeasure L β) =
      (chiReal L β : ℂ) * clusterInner L β (fourierMark θ) f := by
  classical
  let t (ω : Config) (x y : Site) :=
    if y ∈ cluster ω x then conj (mFourier y θ) * Auxiliary257.fFin f (cluster ω x) else 0
  have hm (x y : Site) : Measurable fun ω => t ω x y := by
    simpa [t] using Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if y ∈ A ∧ A = B then conj (mFourier y θ) * Auxiliary257.fFin f A else 0)
      (fun A B ha => by simp [Auxiliary257.fFin_of_infinite ha])
      (fun A B hb => by
        split
        · next h => rw [h.2, Auxiliary257.fFin_of_infinite hb, mul_zero]
        · rfl) x x
  have he (ω : Config) (x : Site) : t ω x 0 =
      if x ∈ cluster ω 0 then Auxiliary257.fFin f (cluster ω 0) else 0 := by
    unfold t
    rw [← mem_cluster_comm ω 0 x]
    split
    · next h => simp [cluster_eq_of_mem h, mFourier_zero]
    · rfl
  have hnorm (ω : Config) (x : Site) : ‖t ω 0 x‖ₑ = ‖t ω x 0‖ₑ := by
    rw [he]
    unfold t
    split
    · simp [← ofReal_norm]
    · rfl
  have hin : (∑' x, ∫⁻ ω, ‖t ω x 0‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    rw [← lintegral_tsum fun x => (hm x 0).eNorm.aemeasurable]
    refine ne_top_of_le_ne_top (full_int hβ hf 0).hasFiniteIntegral.ne (lintegral_mono_ae ?_)
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω h
    simp only [he, Auxiliary257.fFin_of_finite h, lift, eNorm_mul, mass_norm h]
    obtain ⟨A, ha⟩ := h.exists_finset_coe
    rw [← ha, tsum_eq_sum (s := A) (fun x hx => by simp [hx])]
    rw [Finset.sum_congr rfl (g := fun _ => ‖f A‖ₑ) (fun x hx => by simp [hx])]
    simp
  have hinv (ω : Config) (z x y : Site) : t (shiftConfig z ω) (x + z) (y + z) = t ω x y := by
    simp only [t, add_mem_cluster_shiftConfig_iff]
    simp only [cluster_shiftConfig, Auxiliary257.fFin_cov hf.1,
      mFourier_add, map_mul]
    split
    · rw [mul_assoc, ← mul_assoc (conj (mFourier z θ)), Complex.conj_mul',
        Auxiliary257.norm_mFourier_eq_one]
      simp
    · rfl
  have htrans := Auxiliary45.complex_integral_mass_transport L β t hm hinv (by simp_rw [hnorm]; exact hin) hin
  rw [clusterInner, volumeBiasedComplex, mul_div_cancel₀ _ (show (chiReal L β : ℂ) ≠ 0 by
    exact_mod_cast (chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)).ne')]
  refine Eq.trans ?_ (htrans.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω h
    simp only [he, Auxiliary257.fFin_of_finite h]
    obtain ⟨A, ha⟩ := h.exists_finset_coe
    rw [← ha, tsum_eq_sum (s := A) (fun x hx => by simp [hx])]
    rw [Finset.sum_congr rfl (g := fun _ => f A) (fun x hx => by simp [hx])]
    simp [lift, mass_coe]
  · apply integral_congr_ae
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω h
    simp only [t, Auxiliary257.fFin_of_finite h]
    obtain ⟨A, ha⟩ := h.exists_finset_coe
    rw [← ha, tsum_eq_sum (s := A) (fun x hx => by simp [hx])]
    rw [Finset.sum_congr rfl (g := fun x => conj (mFourier x θ) * f A) (fun x hx => by simp [hx]),
      ← Finset.sum_mul, ← map_sum, ← mass_mark, map_mul, mass, Complex.conj_ofReal, mul_assoc]

theorem off_shift (L : ℕ) (β : ℝ≥0) (hf : IsCovariant θ f) (A : Finset Site) (x y : Site) :
    off L β f (A.image (· + x)) (y + x) = mFourier x θ * off L β f A y := by
  unfold off
  rw [← (measurePreserving_shiftConfig L β x).integral_comp', ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [Auxiliary227.clusterOff_shiftConfig, lift_cov hf])

theorem full_boundary (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ)
    (A : Finset Site) :
    mass A * ((chiReal L β : ℂ) * (∑' z, (interaction L z : ℂ) * mFourier z θ) *
        fourierMark θ A * clusterInner L β (fourierMark θ) f) =
      ∑ x ∈ A, boundary L x (off L β f ∅) := by
  have h0 : off L β f ∅ 0 = (chiReal L β : ℂ) * clusterInner L β (fourierMark θ) f := by
    simpa only [off, empty_off] using full_mean hβ hf
  have hx (y : Site) : off L β f ∅ y = mFourier y θ * off L β f ∅ 0 := by
    simpa only [Finset.image_empty, zero_add] using off_shift L β hf.1 ∅ y 0
  have hsum (x : Site) : boundary L x (off L β f ∅) =
      mFourier x θ * ((∑' z, (interaction L z : ℂ) * mFourier z θ) * off L β f ∅ 0) := by
    rw [boundary, ← (Equiv.addRight x).tsum_eq, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hx (z + x), mFourier_add]
    ring
  simp_rw [hsum]
  rw [← Finset.sum_mul, ← mass_mark, h0]
  ring

theorem partition (L : ℕ) (A : Finset Site) (ω : Config) (f : Shape) :
    (∑' B : clustersOff A ω, mass B * ((mergeRate L A B).toReal : ℂ) * f B) =
      ∑' y, (attachWeight L A y : ℂ) * lift f (clusterOff A ω y) := by
  classical
  -- Site injection as in Z6.Proofs.DeletedMeanPhasedAttachmentVolume.
  let e := fun p : Σ B : clustersOff A ω, B.1 => (p.2 : Site)
  let g (y : Site) := (attachWeight L A y : ℂ) * lift f (clusterOff A ω y)
  have hg : Summable g := (boundary_sum L A (fun y => lift f (clusterOff A ω y))).1
  have he (p) : clusterOff A ω (e p) = p.1.1 := by
    rcases p with ⟨⟨B, x, hx, rfl⟩, y, hy⟩
    exact (clusterOff_of_notMem (Auxiliary49.not_mem_of_mem_cluster_closeAt hx hy) ω).trans
      (cluster_eq_of_mem hy)
  have hinj : Function.Injective e := by
    rintro ⟨B, x⟩ ⟨C, y⟩ h
    have hBC : B = C := Subtype.ext
      ((he ⟨B, x⟩).symm.trans ((congrArg (clusterOff A ω) h).trans (he ⟨C, y⟩)))
    subst C
    exact congrArg (Sigma.mk B) (Subtype.ext h : x = y)
  have hr : Function.support g ⊆ Set.range e := by
    intro x hx
    by_cases h : x ∈ A
    · exact (hx (by simp [g, clusterOff_of_mem h, lift, mass])).elim
    exact ⟨⟨⟨cluster (closeAt A ω) x, x, h, rfl⟩, x, mem_cluster_self _ _⟩, rfl⟩
  have hs : Summable (g ∘ e) := hg.comp_injective hinj
  calc
    _ = ∑' B : clustersOff A ω, ∑' y : B.val, g (e ⟨B, y⟩) := by
      refine tsum_congr fun B => ?_
      rw [Auxiliary49.mergeRate_finite_left, Auxiliary257.toReal_tsum_ofReal
        (fun _ => Auxiliary257.attachWeight_nonneg L A _), Complex.ofReal_tsum, ← tsum_mul_left,
        ← tsum_mul_right]
      refine tsum_congr fun y => ?_
      simp only [g, he, lift]
      change mass B * (attachWeight L A y : ℂ) * f B = (attachWeight L A y : ℂ) * (mass B * f B)
      ring
    _ = _ := hs.tsum_sigma.symm.trans (hinj.tsum_eq hr)

theorem attach_support (L : ℕ) (A : Finset Site) : {y | attachWeight L A y ≠ 0}.Finite := by
  refine (A.finite_toSet.biUnion fun x _ => Auxiliary710.interaction_support_finite L x).subset ?_
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ x ∈ A, interaction L (y - x) ≠ 0 from hy)
  exact Set.mem_biUnion hx hxy

noncomputable def op (L : ℕ) (β : ℝ≥0) (f : Shape) (A : Set Site) : ℂ :=
  (flowG L β * chiReal L β : ℝ) * contactOperator L β f A

theorem lift_op_integral (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (A : Finset Site) (f : Shape) :
    lift (op L β f) A =
      ∫ ω, ∑' B : clustersOff A ω, mass B * ((mergeRate L A B).toReal : ℂ) * f B
        ∂percolationMeasure L β := by
  by_cases h : A.card = 0
  · rw [lift, mass_coe, h]
    simp only [Nat.cast_zero, zero_mul]
    simp_rw [partition, Finset.card_eq_zero.mp h]
    simp [attachWeight]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd : ((flowG L β * chiReal L β : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hG hχ).ne'
  rw [lift, mass_coe, op, contactOperator, finLift_coe,
    Complex.ofReal_mul (flowG L β * chiReal L β), Complex.ofReal_natCast,
    ← mul_assoc, mul_comm (A.card : ℂ),
    mul_inv_cancel_left₀ (mul_ne_zero hd (Nat.cast_ne_zero.mpr h))]
  rfl

theorem apply_op (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hf : f ∈ clusterHilbert L β θ) (A : Finset Site) :
    lift (op L β f) A = ∑ x ∈ A, boundary L x (off L β f A) := by
  rw [lift_op_integral hβ hG A f, ← (boundary_sum L A (off L β f A)).2]
  have hs (y : Site) : Integrable
      (fun ω => (attachWeight L A y : ℂ) * lift f (clusterOff A ω y)) (percolationMeasure L β) :=
    (off_int hβ hf A y).const_mul _
  simp only [partition, off, ← integral_const_mul]
  refine (integral_tsum_of_summable_integral_norm hs ?_).symm
  refine summable_of_ne_finset_zero (s := (attach_support L A).toFinset) fun y hy => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hy
  simp [hy]

open scoped Pointwise in
theorem op_cov (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hf : f ∈ clusterHilbert L β θ) : IsCovariant θ (op L β f) := by
  intro K hK z
  obtain ⟨A, rfl⟩ := hK.exists_finset_coe
  have himg : z +ᵥ (A : Set Site) = ↑(A.image (· + z)) := by
    rw [Finset.coe_image]
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩
  rw [himg]
  by_cases h : A.card = 0
  · simp only [op, contactOperator, finLift_coe,
      Finset.card_image_of_injective _ (add_left_injective z), h]
    simp
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr h)
  have he := apply_op hβ hG hf (A.image (· + z))
  rw [lift, mass_coe, Finset.card_image_of_injective _ (add_left_injective z)] at he
  rw [he, mul_left_comm, ← mass_coe, ← lift, apply_op hβ hG hf, ← (boundary_sum _ _ _).2,
    ← (boundary_sum _ _ _).2, ← (Equiv.addRight z).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, Auxiliary227.attachWeight_image, off_shift L β hf.1]
  ring

noncomputable def del (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (f : Shape) (A : Set Site) :=
  (chiReal L β : ℂ) * (∑' z, (interaction L z : ℂ) * mFourier z θ) * fourierMark θ A *
    clusterInner L β (fourierMark θ) f - op L β f A

theorem del_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hf : f ∈ clusterHilbert L β θ) (A : Finset Site) :
    lift (del L β θ f) A = ∑ x ∈ A, boundary L x (delta L β f A) := by
  rw [lift, del, mul_sub, full_boundary hβ hf, ← lift, apply_op hβ hG hf,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => boundary_sub L x _ _

theorem del_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hf : f ∈ clusterHilbert L β θ) (A : Finset Site) :
    let diff := fun (y : Site) ω => lift f (cluster ω y) - lift f (clusterOff A ω y)
    Summable (fun y => (attachWeight L A y : ℂ) *
      ∫ ω, diff y ω ∂percolationMeasure L β) ∧
    (∀ y, Integrable (diff y) (percolationMeasure L β)) ∧
    lift (del L β θ f) A = ∑' y, (attachWeight L A y : ℂ) *
      ∫ ω, diff y ω ∂percolationMeasure L β := by
  intro diff
  have he (y : Site) : (∫ ω, diff y ω ∂percolationMeasure L β) = delta L β f A y := by
    rw [delta, off, off]
    simp only [empty_off]
    exact integral_sub (full_int hβ hf y) (off_int hβ hf A y)
  simp_rw [he]
  exact ⟨(boundary_sum _ _ _).1, fun y => (full_int hβ hf y).sub (off_int hβ hf A y),
    (del_eq hβ hG hf A).trans (boundary_sum _ _ _).2.symm⟩

theorem young_row (L : ℕ) (f : Shape) (A : Finset Site) (ω : Config) (t χ : ℝ≥0∞) :
    2 * t * χ *
      ‖∑' B : clustersOff A ω, mass B * ((mergeRate L A B).toReal : ℂ) * f B‖ₑ ≤
      t ^ 2 * (∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B) +
      χ ^ 2 * (∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B *
        ‖Auxiliary257.fFin f B‖ₑ ^ 2) := by
  refine (mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans ?_
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun B => ?_
  by_cases h : B.val.Finite
  · rw [eNorm_mul, eNorm_mul, mass_norm h, Auxiliary257.fFin_of_finite h,
      ← ofReal_norm (((mergeRate L A B).toReal : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ 2 * t * χ * (((B.val.encard : ℝ≥0∞) * mergeRate L A B) * ‖f B‖ₑ) := by
        gcongr
        exact ENNReal.ofReal_toReal_le
      _ = ((B.val.encard : ℝ≥0∞) * mergeRate L A B) * (2 * (t * (χ * ‖f B‖ₑ))) := by ring
      _ ≤ ((B.val.encard : ℝ≥0∞) * mergeRate L A B) * (t ^ 2 + (χ * ‖f B‖ₑ) ^ 2) :=
        mul_le_mul_right (Auxiliary257.two_mul_le_sq_add _ _) _
      _ = _ := by ring
  · simp [mass_inf h]

theorem fFin_mem (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    volumeBiased L β (fun K => (‖Auxiliary257.fFin f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  refine lt_of_eq_of_lt (Auxiliary257.volumeBiased_congr hβ ?_) hf.2
  intro A hA _
  rw [Auxiliary257.fFin_of_finite hA]

theorem pair_int {g : Shape} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hg : g ∈ clusterHilbert L β θ) :
    Integrable (fun p => conj (f p.1) * g p.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have ht (u : Shape) (hu : u ∈ clusterHilbert L β θ) :
      (∫⁻ p, ‖u p.1‖ₑ ^ 2 ∂rootedLaw L β) < ⊤ := by
    rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun K => ‖u K‖ₑ ^ 2)]
    exact hu.2
  refine lt_of_le_of_lt ?_ ((lintegral_add_left'
    (Auxiliary257.aemeasurable_rootedLaw L β (fun p => ‖f p.1‖ₑ ^ 2)) _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ht f hf, ht g hg⟩))
  refine lintegral_mono fun p => ?_
  simp only [← ofReal_norm, norm_mul, Complex.norm_conj, ENNReal.ofReal_mul (norm_nonneg _)]
  exact (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans
    (Auxiliary257.two_mul_le_sq_add _ _)

theorem inner_fin (f g : Shape) (L : ℕ) (β : ℝ≥0) :
    clusterInner L β f (contactOperator L β g) =
    clusterInner L β (Auxiliary257.fFin f) (contactOperator L β (Auxiliary257.fFin g)) := by
  rw [Auxiliary257.contactOperator_fFin L β g]
  unfold clusterInner volumeBiasedComplex
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  exact Auxiliary257.enc_mul_eq fun h => by rw [Auxiliary257.fFin_of_finite h]

theorem inner_fin' (f g : Shape) (L : ℕ) (β : ℝ≥0) :
    clusterInner L β (contactOperator L β f) g =
    clusterInner L β (contactOperator L β (Auxiliary257.fFin f)) (Auxiliary257.fFin g) := by
  rw [Auxiliary257.contactOperator_fFin L β f]
  unfold clusterInner volumeBiasedComplex
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  exact Auxiliary257.enc_mul_eq fun h => by rw [Auxiliary257.fFin_of_finite h]

end Auxiliary468
end Z6
