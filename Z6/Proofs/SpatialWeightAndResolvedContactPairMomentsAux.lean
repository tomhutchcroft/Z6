module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Evolution.ContactoperatorSelfAdjointAux
import PercLib.Probability.MassTransport
import Z6.Bridge.Law

/-!
# Swapping the two clusters of the resolved one-contact law

The resolved one-contact numerator is expressed through site sums, and the mass-transport
principle exchanges the root cluster and the exterior cluster.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary583

abbrev Site := Fin 6 → ℤ

/-- Numerator of the resolved one-contact law for a test depending only on the four sites. -/
noncomputable def numQ (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (A : Set Site) : ℝ≥0∞ :=
  ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
    ∑' (b : A) (x : A) (c : F.val) (y : F.val),
      ENNReal.ofReal (interaction L (c.val - x.val)) * g ω b.val x.val c.val y.val

/-- The four-fold sum over two clusters as a sum over `Site⁴`. -/
noncomputable def S4 (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (u v : Site) : ℝ≥0∞ :=
  ∑' q : Site × Site × Site × Site,
    if q.1 ∈ cluster ω u ∧ q.2.1 ∈ cluster ω u ∧ q.2.2.1 ∈ cluster ω v ∧
        q.2.2.2 ∈ cluster ω v then
      ENNReal.ofReal (interaction L (q.2.2.1 - q.2.1)) * g ω q.1 q.2.1 q.2.2.1 q.2.2.2
    else 0

theorem tsum_sub (A : Set Site) (f : Site → ℝ≥0∞) :
    ∑' b : A, f b = ∑' b, if b ∈ A then f b else 0 := by
  rw [tsum_subtype A f]
  exact tsum_congr fun b => by by_cases hb : b ∈ A <;> simp [hb]

theorem tsum_prod4 (F : Site → Site → Site → Site → ℝ≥0∞) :
    ∑' q : Site × Site × Site × Site, F q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑' a, ∑' b, ∑' c, ∑' d, F a b c d := by
  rw [tsum_prod (f := fun a (r : Site × Site × Site) => F a r.1 r.2.1 r.2.2)]
  refine tsum_congr fun a => ?_
  rw [tsum_prod (f := fun b (r : Site × Site) => F a b r.1 r.2)]
  refine tsum_congr fun b => ?_
  rw [tsum_prod (f := fun c d => F a b c d)]

theorem tsum4_sub (A F : Set Site) (h : Site → Site → Site → Site → ℝ≥0∞) :
    ∑' (b : A) (x : A) (c : F) (y : F), h b x c y =
      ∑' q : Site × Site × Site × Site,
        if q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ F ∧ q.2.2.2 ∈ F then
          h q.1 q.2.1 q.2.2.1 q.2.2.2 else 0 := by
  rw [tsum_prod4 (fun a b c d => if a ∈ A ∧ b ∈ A ∧ c ∈ F ∧ d ∈ F then h a b c d else 0),
    tsum_sub A (fun b => ∑' (x : A) (c : F) (y : F), h b x c y)]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ A
  · simp only [hb, ite_true]
    rw [tsum_sub A (fun x => ∑' (c : F) (y : F), h b x c y)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [hx, ite_true]
      rw [tsum_sub F (fun c => ∑' (y : F), h b x c y)]
      refine tsum_congr fun c => ?_
      by_cases hc : c ∈ F
      · simp only [hc, ite_true]
        rw [tsum_sub F (fun y => h b x c y)]
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ F <;> simp [hy]
      · simp [hc]
    · simp [hx]
  · simp [hb]

theorem S4_eq_inner (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (u v : Site) :
    ∑' (b : cluster ω u) (x : cluster ω u) (c : cluster ω v) (y : cluster ω v),
      ENNReal.ofReal (interaction L (c.val - x.val)) * g ω b.val x.val c.val y.val =
      S4 L g ω u v :=
  tsum4_sub (cluster ω u) (cluster ω v)
    (fun b x c y => ENNReal.ofReal (interaction L (c - x)) * g ω b x c y)

/-- The transport kernel between the clusters of two sites. -/
noncomputable def tt (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (u v : Site) : ℝ≥0∞ :=
  if v ∈ cluster ω u then 0 else
    ((cluster ω u).encard : ℝ≥0∞)⁻¹ * ((cluster ω v).encard : ℝ≥0∞)⁻¹ * S4 L g ω u v

theorem tt_root (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (hfin : ∀ x, (cluster ω x).Finite) :
    ∑' v, tt L g ω 0 v =
      numQ L g ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) := by
  have hpart := Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun C => ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * (((C.encard : ℝ≥0∞))⁻¹ *
      ∑' (b : cluster ω 0) (x : cluster ω 0) (c : C) (y : C),
        ENNReal.ofReal (interaction L (c.val - x.val)) * g ω b.val x.val c.val y.val))
  have h1 : ∑' v, tt L g ω 0 v = ∑' y : Site, if cluster ω y = cluster ω 0 then 0 else
      ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * (((cluster ω y).encard : ℝ≥0∞)⁻¹ *
      ∑' (b : cluster ω 0) (x : cluster ω 0) (c : cluster ω y) (y' : cluster ω y),
        ENNReal.ofReal (interaction L (c.val - x.val)) * g ω b.val x.val c.val y'.val) := by
    refine tsum_congr fun v => ?_
    have hiff : cluster ω v = cluster ω 0 ↔ v ∈ cluster ω 0 :=
      ⟨fun h => h ▸ mem_cluster_self ω v, fun h => cluster_eq_of_mem h⟩
    unfold tt
    rw [S4_eq_inner]
    by_cases hv : v ∈ cluster ω 0
    · simp [hv, hiff.2 hv]
    · simp only [hv, ite_false, (not_congr hiff).2 hv]
      ring
  rw [h1, hpart, numQ, div_eq_mul_inv, mul_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  obtain ⟨C, hC, hne⟩ := C
  obtain ⟨x, rfl⟩ := hC
  have h0 : ((cluster ω x).encard : ℝ≥0∞) ≠ 0 := by
    have : (cluster ω x).Nonempty := ⟨x, mem_cluster_self ω x⟩
    simpa using this.ne_empty
  have ht : ((cluster ω x).encard : ℝ≥0∞) ≠ ⊤ := by
    exact_mod_cast Set.encard_ne_top_iff.mpr (hfin x)
  simp only
  rw [mul_comm ((cluster ω 0).encard : ℝ≥0∞)⁻¹, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ht, one_mul, mul_comm]

theorem S4_shift (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (hc : ∀ (z : Site) (ω : Bond → Bool) (b x c y : Site),
      g (shiftConfig z ω) (b + z) (x + z) (c + z) (y + z) = g ω b x c y)
    (z : Site) (ω : Bond → Bool) (u v : Site) :
    S4 L g (shiftConfig z ω) (u + z) (v + z) = S4 L g ω u v := by
  unfold S4
  rw [← (Equiv.addRight ((z, z, z, z) : Site × Site × Site × Site)).tsum_eq]
  refine tsum_congr fun q => ?_
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_mem_cluster_shiftConfig_iff,
    add_sub_add_right_eq_sub, hc]

theorem tt_shift (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (hc : ∀ (z : Site) (ω : Bond → Bool) (b x c y : Site),
      g (shiftConfig z ω) (b + z) (x + z) (c + z) (y + z) = g ω b x c y)
    (ω : Bond → Bool) (z u v : Site) :
    tt L g (shiftConfig z ω) (z + u) (z + v) = tt L g ω u v := by
  rw [add_comm z u, add_comm z v]
  unfold tt
  rw [S4_shift L g hc, add_mem_cluster_shiftConfig_iff, cluster_shiftConfig,
    cluster_shiftConfig, (add_left_injective z).encard_image, (add_left_injective z).encard_image]

theorem S4_swap (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (u v : Site) :
    S4 L (fun ω b x c y => g ω y c x b) ω v u = S4 L g ω u v := by
  unfold S4
  let σ : Site × Site × Site × Site ≃ Site × Site × Site × Site :=
    ⟨fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1), fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1),
      fun q => rfl, fun q => rfl⟩
  symm
  rw [← σ.tsum_eq]
  refine tsum_congr fun q => ?_
  have hI : interaction L (q.2.1 - q.2.2.1) = interaction L (q.2.2.1 - q.2.1) := by
    rw [← Bridge.interaction_neg, neg_sub]
  by_cases h : q.1 ∈ cluster ω v ∧ q.2.1 ∈ cluster ω v ∧ q.2.2.1 ∈ cluster ω u ∧
      q.2.2.2 ∈ cluster ω u
  · have h' : q.2.2.2 ∈ cluster ω u ∧ q.2.2.1 ∈ cluster ω u ∧ q.2.1 ∈ cluster ω v ∧
        q.1 ∈ cluster ω v := by tauto
    simp only [σ, Equiv.coe_fn_mk, h, and_self, ite_true, hI]
  · have h' : ¬ (q.2.2.2 ∈ cluster ω u ∧ q.2.2.1 ∈ cluster ω u ∧ q.2.1 ∈ cluster ω v ∧
        q.1 ∈ cluster ω v) := by tauto
    simp only [σ, Equiv.coe_fn_mk, h, h', ite_false]

theorem tt_swap (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (ω : Bond → Bool) (u : Site) :
    tt L g ω u 0 = tt L (fun ω b x c y => g ω y c x b) ω 0 u := by
  unfold tt
  rw [S4_swap, mem_cluster_comm ω 0 u, mul_comm (((cluster ω u).encard : ℝ≥0∞)⁻¹)]

theorem measurableSet_mem (x a : Site) : MeasurableSet {ω : Bond → Bool | a ∈ cluster ω x} :=
  Measurable.setOf ((measurable_set_mem a).comp (Bridge.measurable_cluster x))

theorem measurable_tt (L : ℕ) (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (hm : ∀ b x c y, Measurable fun ω => g ω b x c y) (u v : Site) :
    Measurable fun ω => tt L g ω u v := by
  have hS : Measurable fun ω => S4 L g ω u v := by
    refine Measurable.tsum fun q => ?_
    refine Measurable.ite ?_ (measurable_const.mul (hm _ _ _ _)) measurable_const
    exact (measurableSet_mem u q.1).inter ((measurableSet_mem u q.2.1).inter
      ((measurableSet_mem v q.2.2.1).inter (measurableSet_mem v q.2.2.2)))
  have he : ∀ x, Measurable fun ω : Bond → Bool => (((cluster ω x).encard : ℝ≥0∞))⁻¹ :=
    fun x => (Bridge.measurable_coe_encard.comp
      (Bridge.measurable_cluster x)).inv
  exact Measurable.ite (measurableSet_mem u v) measurable_const (((he u).mul (he v)).mul hS)

theorem rootBracket_swap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞)
    (hm : ∀ b x c y, Measurable fun ω => g ω b x c y)
    (hc : ∀ (z : Site) (ω : Bond → Bool) (b x c y : Site),
      g (shiftConfig z ω) (b + z) (x + z) (c + z) (y + z) = g ω b x c y) :
    rootBracket L β (fun ω A => numQ L g ω A) =
      rootBracket L β (fun ω A => numQ L (fun ω b x c y => g ω y c x b) ω A) := by
  have key : ∀ g' : (Bond → Bool) → Site → Site → Site → Site → ℝ≥0∞,
      rootBracket L β (fun ω A => numQ L g' ω A) =
        ∫⁻ ω, ∑' v, tt L g' ω 0 v ∂percolationMeasure L β := by
    intro g'
    unfold rootBracket
    refine lintegral_congr_ae ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    rw [tt_root L g' ω hω]
  rw [key g, key]
  have hmt := PercLib.Probability.lintegral_mass_transport_add (μ := percolationMeasure L β)
    (fun z ω => shiftConfig z ω) (fun z => measurePreserving_shiftConfig L β z)
    (tt L g) (measurable_tt L g hm) (fun ω z x y => tt_shift L g hc ω z x y)
  rw [hmt]
  exact lintegral_congr fun ω => tsum_congr fun u => tt_swap L g ω u

end Auxiliary583
end Z6

end
