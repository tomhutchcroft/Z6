module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MomentGeneratorAux
import Z6.Foundations.TwoPoint.Translation

/-!
# Moment generator, pair law and `γ_V` (conditional on the four inputs)

`h_box_truncation` and `h_subcritical_uniform_integrability` are not needed (monotone envelope and
dominated convergence).
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary818

open Z6.Auxiliary2965

theorem lattice_moment_deriv {L : ℕ} (hL : 1 ≤ L) (k : ℕ)
    (hfinite : ∀ n (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (finiteMoment L k (boxSites n)) (finiteFlux L k (boxSites n) t)
        (Ici 0) t)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
      (latticeFlux L k β).toReal (Ici 0) β := by
  obtain ⟨c, hβc, hc⟩ := exists_between hβ
  have hc' := ENNReal.coe_toNNReal hc.ne_top
  let b := c.toNNReal
  have hβb : β < b := ENNReal.coe_lt_coe.1 (hc' ▸ hβc)
  have hb : (b : ℝ≥0∞) < criticalIntensity L := hc' ▸ hc
  have hβb' : (β : ℝ) < b := hβb
  have h := hasDerivWithinAt_of_flux_limit (fun t : ℝ => (volumeMoment L t.toNNReal k).toReal)
    (fun t : ℝ => (latticeFlux L k t.toNNReal).toReal) (fun n => finiteMoment L k (boxSites n))
    (fun n => finiteFlux L k (boxSites n)) β.coe_nonneg hβb'
    (fun n => finiteFlux_continuous L k (boxSites n) (zero_boxSites n)) hfinite
    (flux_uniform hL k hb) (fun t ht => by
      have hsub : (t.toNNReal : ℝ≥0∞) < criticalIntensity L :=
        (ENNReal.coe_le_coe.2 (by simpa using Real.toNNReal_le_toNNReal ht.2)).trans_lt hb
      have := moment_limit (L := L) k hsub
      simpa only [Real.toNNReal_coe, Real.coe_toNNReal t ht.1] using this)
    (fun t => by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
      · rw [max_eq_right (le_of_not_ge ht), Real.toNNReal_zero, Real.toNNReal_of_nonpos
          (le_of_not_ge ht)])
  simpa only [Real.toNNReal_coe] using h
noncomputable def inc (k : ℕ) (x y : ℝ≥0∞) : ℝ≥0∞ := (x + y) ^ k - x ^ k
theorem measurable_inc (k : ℕ) (x y : Site) :
    Measurable fun ω : Config => inc k (size (cluster ω x)) (size (cluster ω y)) :=
  (((measurable_size x).add (measurable_size y)).pow_const k).sub ((measurable_size x).pow_const k)
theorem cluster_eq_iff_mem (ω : Config) (a b : Site) :
    cluster ω b = cluster ω a ↔ b ∈ cluster ω a :=
  ⟨fun h => h ▸ mem_cluster_self ω b, cluster_eq_of_mem⟩
def clusterOutsideEquiv (ω : Config) (a : Site) :
    (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω a}, B.1) ≃
      {b : Site // b ∉ cluster ω a} where
  toFun p := ⟨p.2.1, fun h => p.1.2.2 (by
    rcases p.1.2.1 with ⟨b, hb⟩
    exact hb ▸ ((cluster_eq_of_mem (hb.symm ▸ p.2.2)).symm.trans
      ((cluster_eq_iff_mem ω a p.2.1).2 h)))⟩
  invFun b := ⟨⟨cluster ω b, ⟨b, rfl⟩, fun h => b.2 ((cluster_eq_iff_mem ω a b).1 h)⟩,
    ⟨b, mem_cluster_self ω b⟩⟩
  left_inv p := by
    rcases p with ⟨⟨B, ⟨x, rfl⟩, hB⟩, ⟨b, hb⟩⟩
    apply Sigma.subtype_ext
    · exact Subtype.ext (cluster_eq_of_mem hb)
    · rfl
  right_inv _ := rfl
theorem sum_cluster_edges (L : ℕ) (f : Set Site → ℝ≥0∞) (ω : Config) (x : Site) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
      mergeRate L (cluster ω x) B * f B) =
    ∑' a : cluster ω x, ∑' b : {b : Site // b ∉ cluster ω x},
      rate L a b * f (cluster ω b) := by
  conv_lhs =>
    enter [1, B]
    rw [mergeRate, ← ENNReal.tsum_mul_right]
    enter [1, a]
    rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm (f := fun (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x})
    (a : cluster ω x) => ∑' b : B.1, ENNReal.ofReal (interaction L ((b : Site) - a)) * f B)]
  refine tsum_congr fun a => ?_
  rw [← (clusterOutsideEquiv ω x).tsum_eq, tsum_sigma']
  refine tsum_congr fun B => ?_
  refine tsum_congr fun b => ?_
  have hB : cluster ω b = B.1 := by
    rcases B.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ b.2)).trans hu
  change _ = rate L a b * f (cluster ω b)
  rw [hB]
theorem sum_cluster_rows (L : ℕ) (f : Set Site → ℝ≥0∞) (ω : Config) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      mergeRate L (cluster ω 0) B * f B) =
    ∑' a : Site, ∑' b : Site,
      (open Classical in if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
        rate L a b * f (cluster ω b) else 0) := by
  classical
  rw [sum_cluster_edges]
  let g (a b : Site) := rate L a b * f (cluster ω b)
  change (∑' a : cluster ω 0, ∑' b : ↥((cluster ω 0)ᶜ), g a b) = _
  rw [tsum_subtype (cluster ω 0) (fun a => ∑' b : ↥((cluster ω 0)ᶜ), g a b)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ cluster ω 0
  · rw [Set.indicator_of_mem ha, tsum_subtype (cluster ω 0)ᶜ (g a)]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ cluster ω 0 <;> simp [ha, hb, g]
  · simp [ha]
theorem split_gain {a c : ℝ≥0∞} (k : ℕ) (ha : a ≠ ⊤) (hc : c ≠ ⊤) :
    (a + c) ^ (k + 1) - (a ^ (k + 1) + c ^ (k + 1)) =
      a * inc k a c + c * inc k c a := by
  have h1 : a ^ k ≤ (a + c) ^ k := by gcongr; exact le_self_add
  have h2 : c ^ k ≤ (a + c) ^ k := by gcongr; exact le_add_self
  have e1 : (a + c) ^ k = inc k a c + a ^ k := (tsub_add_cancel_of_le h1).symm
  have e2 : (a + c) ^ k = inc k c a + c ^ k := by
    unfold inc
    rw [add_comm c a]
    exact (tsub_add_cancel_of_le h2).symm
  have hY : a ^ (k + 1) + c ^ (k + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ha, ENNReal.pow_ne_top hc⟩
  have : (a + c) ^ (k + 1) = (a * inc k a c + c * inc k c a) + (a ^ (k + 1) + c ^ (k + 1)) := by
    calc (a + c) ^ (k + 1) = a * (a + c) ^ k + c * (a + c) ^ k := by
          rw [pow_succ]; ring
      _ = a * (inc k a c + a ^ k) + c * (inc k c a + c ^ k) := by rw [← e1, ← e2]
      _ = _ := by ring
  rw [this, ENNReal.add_sub_cancel_right hY]
open Classical in
noncomputable def row2 (L k : ℕ) (ω : Config) (x y : Site) : ℝ≥0∞ :=
  if x ∈ cluster ω 0 ∧ y ∉ cluster ω 0 then
    rate L x y * (size (cluster ω y) * inc k (size (cluster ω y)) (size (cluster ω 0)) /
      size (cluster ω 0))
  else 0
theorem bracket_integrand (L k : ℕ) (ω : Config) (hω : ∀ x, (cluster ω x).Finite) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B *
          ((((cluster ω 0).encard : ℝ≥0∞) + ((B : Set Site).encard : ℝ≥0∞)) ^ (k + 1) -
            (((cluster ω 0).encard : ℝ≥0∞) ^ (k + 1) +
              ((B : Set Site).encard : ℝ≥0∞) ^ (k + 1)))) /
      ((cluster ω 0).encard : ℝ≥0∞) =
    ∑' x : Site, ∑' y : Site, (row L k ω x y + row2 L k ω x y) := by
  classical
  rw [sum_cluster_rows L (fun B => ((((cluster ω 0).encard : ℝ≥0∞) + (B.encard : ℝ≥0∞)) ^ (k + 1) -
    (((cluster ω 0).encard : ℝ≥0∞) ^ (k + 1) + (B.encard : ℝ≥0∞) ^ (k + 1)))) ω]
  have ha0 : size (cluster ω 0) ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have ha : size (cluster ω 0) ≠ ⊤ := by
    simpa [size] using (Set.encard_ne_top_iff.2 (hω 0))
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  by_cases h : x ∈ cluster ω 0 ∧ y ∉ cluster ω 0
  · have hc : size (cluster ω y) ≠ ⊤ := by
      simpa [size] using (Set.encard_ne_top_iff.2 (hω y))
    have hinv : size (cluster ω 0) * (size (cluster ω 0))⁻¹ = 1 := ENNReal.mul_inv_cancel ha0 ha
    simp only [row, row2, h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
    rw [show (((cluster ω 0).encard : ℝ≥0∞) + ((cluster ω y).encard : ℝ≥0∞)) ^ (k + 1) -
      (((cluster ω 0).encard : ℝ≥0∞) ^ (k + 1) + ((cluster ω y).encard : ℝ≥0∞) ^ (k + 1)) =
      size (cluster ω 0) * inc k (size (cluster ω 0)) (size (cluster ω y)) +
        size (cluster ω y) * inc k (size (cluster ω y)) (size (cluster ω 0)) from
      split_gain k ha hc, div_eq_mul_inv]
    unfold inc
    calc rate L x y * (size (cluster ω 0) * ((size (cluster ω 0) + size (cluster ω y)) ^ k -
          size (cluster ω 0) ^ k) + size (cluster ω y) * inc k (size (cluster ω y))
            (size (cluster ω 0))) * (size (cluster ω 0))⁻¹ =
        rate L x y * ((size (cluster ω 0) + size (cluster ω y)) ^ k - size (cluster ω 0) ^ k) *
          (size (cluster ω 0) * (size (cluster ω 0))⁻¹) +
        rate L x y * (size (cluster ω y) * inc k (size (cluster ω y)) (size (cluster ω 0)) *
          (size (cluster ω 0))⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]; rfl
  · simp [h, row, row2]
theorem size_image_add (A : Set Site) (z : Site) : size ((· + z) '' A) = size A := by
  unfold size
  rw [(add_left_injective z).encard_image]
open Classical in
noncomputable def q1 (L k : ℕ) (ω : Config) (x : Site) (A : Set Site) : ℝ≥0∞ :=
  ∑' y : Site, if y ∈ A then 0 else rate L x y * inc k (size A) (size (cluster ω y))
open Classical in
noncomputable def q2 (L k : ℕ) (ω : Config) (x : Site) (A : Set Site) : ℝ≥0∞ :=
  ∑' y : Site, if y ∈ A then 0 else
    rate L x y * (size (cluster ω y) * inc k (size (cluster ω y)) (size A) / size A)
theorem measurable_q1 (L k : ℕ) (x a : Site) : Measurable fun ω => q1 L k ω a (cluster ω x) := by
  classical
  exact Measurable.tsum fun y => measurable_const.ite (measurable_mem x y)
    (measurable_const.mul (measurable_inc k x y))
theorem measurable_q2 (L k : ℕ) (x a : Site) : Measurable fun ω => q2 L k ω a (cluster ω x) := by
  classical
  exact Measurable.tsum fun y => measurable_const.ite (measurable_mem x y)
    (measurable_const.mul ((((measurable_size y).mul (measurable_inc k y x))).div
      (measurable_size x)))
theorem q1_shift (L k : ℕ) (ω : Config) (a z : Site) (A : Set Site) :
    q1 L k (shiftConfig z ω) (a + z) ((· + z) '' A) = q1 L k ω a A := by
  classical
  unfold q1
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun y => ?_
  change (if y + z ∈ (· + z) '' A then 0 else rate L (a + z) (y + z) *
    inc k (size ((· + z) '' A)) (size (cluster (shiftConfig z ω) (y + z)))) = _
  rw [size_image_add, size_shift]
  exact if_congr ((add_left_injective z).mem_set_image) rfl
    (by simp only [rate, add_sub_add_right_eq_sub])
theorem q2_shift (L k : ℕ) (ω : Config) (a z : Site) (A : Set Site) :
    q2 L k (shiftConfig z ω) (a + z) ((· + z) '' A) = q2 L k ω a A := by
  classical
  unfold q2
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun y => ?_
  change (if y + z ∈ (· + z) '' A then 0 else rate L (a + z) (y + z) *
    (size (cluster (shiftConfig z ω) (y + z)) * inc k (size (cluster (shiftConfig z ω) (y + z)))
      (size ((· + z) '' A)) / size ((· + z) '' A))) = _
  rw [size_image_add, size_shift]
  exact if_congr ((add_left_injective z).mem_set_image) rfl
    (by simp only [rate, add_sub_add_right_eq_sub])
theorem lintegral_row_eq (L k : ℕ) (β : ℝ≥0) :
    (∫⁻ ω, ∑' x : Site, ∑' y : Site, row L k ω x y ∂percolationMeasure L β) =
      ∫⁻ ω, size (cluster ω 0) * q1 L k ω 0 (cluster ω 0) ∂percolationMeasure L β := by
  classical
  have he (ω : Config) (x : Site) :
      (∑' y, row L k ω x y) = if x ∈ cluster ω 0 then q1 L k ω x (cluster ω 0) else 0 := by
    by_cases hx : x ∈ cluster ω 0 <;> simp [q1, row, inc, hx, ite_not]
  simp_rw [he]
  exact reroot_rows L β (q1 L k) (measurable_q1 L k) (q1_shift L k)
theorem lintegral_row2_eq (L k : ℕ) (β : ℝ≥0) :
    (∫⁻ ω, ∑' x : Site, ∑' y : Site, row2 L k ω x y ∂percolationMeasure L β) =
      ∫⁻ ω, size (cluster ω 0) * q2 L k ω 0 (cluster ω 0) ∂percolationMeasure L β := by
  classical
  have he (ω : Config) (x : Site) :
      (∑' y, row2 L k ω x y) = if x ∈ cluster ω 0 then q2 L k ω x (cluster ω 0) else 0 := by
    by_cases hx : x ∈ cluster ω 0 <;> simp [q2, row2, hx, ite_not]
  simp_rw [he]
  exact reroot_rows L β (q2 L k) (measurable_q2 L k) (q2_shift L k)
theorem lintegral_swap (L : ℕ) (β : ℝ≥0) (g : Config → Site → Site → ℝ≥0∞)
    (hmeas : ∀ x y, Measurable fun ω => g ω x y)
    (hcov : ∀ ω x y z, g (shiftConfig z ω) (x + z) (y + z) = g ω x y) :
    (∫⁻ ω, ∑' y : Site, g ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x : Site, g ω x 0 ∂percolationMeasure L β := by
  rw [lintegral_tsum fun y => (hmeas 0 y).aemeasurable,
    lintegral_tsum fun x => (hmeas x 0).aemeasurable,
    ← (Equiv.neg Site).tsum_eq (fun x => ∫⁻ ω, g ω x 0 ∂percolationMeasure L β)]
  refine tsum_congr fun b => ?_
  change (∫⁻ ω, g ω 0 b ∂percolationMeasure L β) = ∫⁻ ω, g ω (-b) 0 ∂percolationMeasure L β
  rw [← (measurePreserving_shiftConfig L β (-b)).lintegral_comp (hmeas (-b) 0)]
  refine lintegral_congr fun ω => ?_
  simpa only [zero_add, add_neg_cancel] using (hcov ω 0 b (-b)).symm
theorem measurable_row (L k : ℕ) (a b : Site) : Measurable fun ω => row L k ω a b := by
  classical
  exact (measurable_const.mul (measurable_inc k 0 b)).ite
    ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const
open Classical in
noncomputable def contact (L k : ℕ) (ω : Config) (x y : Site) : ℝ≥0∞ :=
  if y ∈ cluster ω x then 0 else
    rate L x y * (size (cluster ω y) * inc k (size (cluster ω y)) (size (cluster ω x)))
theorem lintegral_row2_eq_row (L k : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' x : Site, ∑' y : Site, row2 L k ω x y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x : Site, ∑' y : Site, row L k ω x y ∂percolationMeasure L β := by
  classical
  rw [lintegral_row2_eq, lintegral_row_eq]
  have hmeas (x y : Site) : Measurable fun ω => contact L k ω x y :=
    measurable_const.ite (measurable_mem x y)
      (measurable_const.mul ((measurable_size y).mul (measurable_inc k y x)))
  have hcov (ω : Config) (x y z : Site) :
      contact L k (shiftConfig z ω) (x + z) (y + z) = contact L k ω x y := by
    unfold contact
    refine if_congr (add_mem_cluster_shiftConfig_iff z ω x y) rfl ?_
    rw [size_shift, size_shift]
    simp only [rate, add_sub_add_right_eq_sub]
  have h2 : (∫⁻ ω, size (cluster ω 0) * q2 L k ω 0 (cluster ω 0) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' y : Site, contact L k ω 0 y ∂percolationMeasure L β := by
    refine lintegral_congr_ae ((ae_finite_clusters hβ).mono fun ω hω => ?_)
    have ha0 : size (cluster ω 0) ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have ha : size (cluster ω 0) ≠ ⊤ := by simpa [size] using (Set.encard_ne_top_iff.2 (hω 0))
    have hinv : size (cluster ω 0) * (size (cluster ω 0))⁻¹ = 1 := ENNReal.mul_inv_cancel ha0 ha
    unfold q2
    beta_reduce
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ cluster ω 0
    · simp [contact, hy]
    · simp only [contact, hy, ↓reduceIte, div_eq_mul_inv]
      calc size (cluster ω 0) * (rate L 0 y * (size (cluster ω y) *
          inc k (size (cluster ω y)) (size (cluster ω 0)) * (size (cluster ω 0))⁻¹)) =
          rate L 0 y * (size (cluster ω y) * inc k (size (cluster ω y)) (size (cluster ω 0))) *
            (size (cluster ω 0) * (size (cluster ω 0))⁻¹) := by ring
        _ = _ := by rw [hinv, mul_one]
  have h3 : (∫⁻ ω, ∑' x : Site, contact L k ω x 0 ∂percolationMeasure L β) =
      ∫⁻ ω, size (cluster ω 0) * q1 L k ω 0 (cluster ω 0) ∂percolationMeasure L β := by
    refine lintegral_congr fun ω => ?_
    unfold q1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hr : rate L x 0 = rate L 0 x := by simp [rate, Bridge.interaction_neg]
    by_cases hx : x ∈ cluster ω 0
    · have : (0 : Site) ∈ cluster ω x := (mem_cluster_comm ω x 0).2 hx
      simp [contact, hx, this]
    · have : (0 : Site) ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω x 0).1 h)
      simp only [contact, hx, this, ↓reduceIte, hr]
      ring
  rw [h2, lintegral_swap L β (contact L k) hmeas hcov, h3]
theorem bracket_eq {L : ℕ} (k : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          mergeRate L A B *
            (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
              ((A.encard : ℝ≥0∞) ^ (k + 1) +
                ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) =
      2 * latticeFlux L k β := by
  unfold rootBracket
  have h1 : (∫⁻ ω, (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B *
          ((((cluster ω 0).encard : ℝ≥0∞) + ((B : Set Site).encard : ℝ≥0∞)) ^ (k + 1) -
            (((cluster ω 0).encard : ℝ≥0∞) ^ (k + 1) +
              ((B : Set Site).encard : ℝ≥0∞) ^ (k + 1)))) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x : Site, ∑' y : Site, (row L k ω x y + row2 L k ω x y)
        ∂percolationMeasure L β :=
    lintegral_congr_ae ((ae_finite_clusters hβ).mono fun ω hω => bracket_integrand L k ω hω)
  rw [h1]
  simp_rw [tsum_add]
  have hm : Measurable fun ω : Config => ∑' x : Site, ∑' y : Site, row L k ω x y :=
    Measurable.tsum fun x => Measurable.tsum fun y => measurable_row L k x y
  rw [lintegral_add_left hm, lintegral_row2_eq_row L k hβ, ← two_mul]
  rfl
theorem pair_bracket_rows {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → Set Site → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f A B) =
      ∫⁻ ω, ∑' x : Site, ∑' y : Site,
        (open Classical in if x ∈ cluster ω 0 ∧ y ∉ cluster ω 0 then
          rate L x y * (size (cluster ω y) * f (cluster ω 0) (cluster ω y)) else 0)
        ∂percolationMeasure L β := by
  classical
  unfold rootBracket
  refine lintegral_congr_ae ((ae_finite_clusters hβ).mono fun ω hω => ?_)
  have ha0 : size (cluster ω 0) ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have ha : size (cluster ω 0) ≠ ⊤ := by simpa [size] using (Set.encard_ne_top_iff.2 (hω 0))
  have hinv : size (cluster ω 0) * (size (cluster ω 0))⁻¹ = 1 := ENNReal.mul_inv_cancel ha0 ha
  have h1 : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) B * f (cluster ω 0) B) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B *
          (size (cluster ω 0) * size B * f (cluster ω 0) B) :=
    tsum_congr fun B => by simp only [size]; ring
  show (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) B * f (cluster ω 0) B) / size (cluster ω 0) = _
  rw [h1, sum_cluster_rows L (fun B => size (cluster ω 0) * size B * f (cluster ω 0) B) ω,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  by_cases h : x ∈ cluster ω 0 ∧ y ∉ cluster ω 0
  · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
    calc rate L x y * (size (cluster ω 0) * size (cluster ω y) * f (cluster ω 0) (cluster ω y)) *
          (size (cluster ω 0))⁻¹ =
        rate L x y * (size (cluster ω y) * f (cluster ω 0) (cluster ω y)) *
          (size (cluster ω 0) * (size (cluster ω 0))⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]
  · simp [h]
open Classical in
noncomputable def rowA (L : ℕ) (ω : Config) (x y : Site) : ℝ≥0∞ :=
  if x ∈ cluster ω 0 ∧ y ∉ cluster ω 0 then
    rate L x y * (size (cluster ω y) * size (cluster ω 0)) else 0
open Classical in
noncomputable def rowB (L : ℕ) (ω : Config) (x y : Site) : ℝ≥0∞ :=
  if x ∈ cluster ω 0 ∧ y ∉ cluster ω 0 then
    rate L x y * (size (cluster ω y) * size (cluster ω y)) else 0
theorem latticeFlux_two {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    latticeFlux L 2 β =
      2 * rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
            (A.encard : ℝ≥0∞)) +
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
            ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) := by
  classical
  rw [pair_bracket_rows hβ (fun A _ => (A.encard : ℝ≥0∞)),
    pair_bracket_rows hβ (fun _ B => (B.encard : ℝ≥0∞))]
  change _ = 2 * (∫⁻ ω, ∑' x : Site, ∑' y : Site, rowA L ω x y ∂percolationMeasure L β) +
    ∫⁻ ω, ∑' x : Site, ∑' y : Site, rowB L ω x y ∂percolationMeasure L β
  have hmA : Measurable fun ω : Config => ∑' x : Site, ∑' y : Site, rowA L ω x y :=
    Measurable.tsum fun x => Measurable.tsum fun y =>
      (measurable_const.mul ((measurable_size y).mul (measurable_size 0))).ite
        ((measurable_mem 0 x).inter (measurable_mem 0 y).compl) measurable_const
  rw [← lintegral_const_mul _ hmA, ← lintegral_add_left (hmA.const_mul 2)]
  unfold latticeFlux
  refine lintegral_congr_ae ((ae_finite_clusters hβ).mono fun ω hω => ?_)
  have ha : size (cluster ω 0) ≠ ⊤ := by simpa [size] using (Set.encard_ne_top_iff.2 (hω 0))
  simp_rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  by_cases h : x ∈ cluster ω 0 ∧ y ∉ cluster ω 0
  · simp only [row, rowA, rowB, h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
    have e : (size (cluster ω 0) + size (cluster ω y)) ^ 2 - size (cluster ω 0) ^ 2 =
        2 * (size (cluster ω y) * size (cluster ω 0)) +
          size (cluster ω y) * size (cluster ω y) := by
      have : (size (cluster ω 0) + size (cluster ω y)) ^ 2 = size (cluster ω 0) ^ 2 +
          (2 * (size (cluster ω y) * size (cluster ω 0)) +
            size (cluster ω y) * size (cluster ω y)) := by ring
      rw [this, ENNReal.add_sub_cancel_left (ENNReal.pow_ne_top ha)]
    rw [e]
    ring
  · simp [h, row, rowA, rowB]
noncomputable def aReal (ω : Config) : ℝ := ((cluster ω 0).encard : ℝ≥0∞).toReal
theorem integral_aReal_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Integrable (fun ω => aReal ω ^ p) (percolationMeasure L β) ∧
      ∫ ω, aReal ω ^ p ∂percolationMeasure L β = (volumeMoment L β p).toReal := by
  have hm : Measurable fun ω : Config => size (cluster ω 0) ^ p := (measurable_size 0).pow_const p
  have hfin : ∫⁻ ω, size (cluster ω 0) ^ p ∂percolationMeasure L β ≠ ⊤ :=
    (volumeMoment_lt_top hβ p).ne
  have he : ∀ ω, aReal ω ^ p = (size (cluster ω 0) ^ p).toReal := by
    intro ω
    rw [ENNReal.toReal_pow]
    rfl
  simp_rw [he]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin,
    integral_toReal hm.aemeasurable (ae_lt_top hm hfin)⟩
theorem attachRate_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (A : Finset (Fin 6 → ℤ)) : 0 ≤ attachRate L β k A := by
  have hG : 0 ≤ flowG L β :=
    flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  exact div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
theorem finLift_attachRate_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (K : Set (Fin 6 → ℤ)) : 0 ≤ finLift (attachRate L β 1) K := by
  unfold finLift
  split_ifs
  · exact attachRate_nonneg hβ 1 _
  · exact le_rfl
theorem vbCov_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hΦ : (∫⁻ ω, size (cluster ω 0) * (ENNReal.ofReal
        (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))
        ∂percolationMeasure L β) ≠ ⊤) :
    vbCov L β (attachRate L β 1) (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) =
      (∫⁻ ω, size (cluster ω 0) * (ENNReal.ofReal
        (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))
        ∂percolationMeasure L β).toReal / (volumeMoment L β 2).toReal - 1 := by
  classical
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ1 : 1 ≤ zetaReal L β := one_le_zetaReal hβ'
  have hζ : zetaReal L β = (volumeMoment L β 2).toReal / chiReal L β := by
    simp [zetaReal, Real.toNNReal_coe, volumeMoment_two]
  have hm : 0 < (volumeMoment L β 2).toReal := by
    rw [hζ, one_le_div hχ] at hζ1
    exact hχ.trans_le hζ1
  have hζpos : 0 < zetaReal L β := zero_lt_one.trans_le hζ1
  have hfinae : ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
    (ae_finite_clusters hβ).mono fun ω h => h 0
  obtain ⟨hA1, hA1'⟩ := integral_aReal_pow hβ 1
  obtain ⟨hA2, hA2'⟩ := integral_aReal_pow hβ 2
  have hχint : ∫ ω, aReal ω ∂percolationMeasure L β = chiReal L β := by
    simpa [pow_one, volumeMoment_one, chiReal_coe] using hA1'
  have hA : Integrable aReal (percolationMeasure L β) := by simpa using hA1
  let D : Config → ℝ := fun ω => finLift (attachRate L β 1) (cluster ω 0)
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => finLift_attachRate_nonneg hβ _
  have hmean' : ∫ ω, aReal ω * D ω ∂percolationMeasure L β = chiReal L β := by
    have h := hmean
    unfold volumeBiasedReal at h
    rw [div_eq_one_iff_eq hχ.ne'] at h
    exact h
  have hAD : Integrable (fun ω => aReal ω * D ω) (percolationMeasure L β) := by
    by_contra hn
    rw [integral_undef hn] at hmean'
    exact hχ.ne hmean'
  have hΦm : AEMeasurable (fun ω => size (cluster ω 0) * (ENNReal.ofReal
      (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))) (percolationMeasure L β) :=
    aemeasurable_comp_cluster' hβ (fun K => size K * (ENNReal.ofReal
      (finLift (attachRate L β 1) K) * size K))
  have hΦe : ∀ ω, (size (cluster ω 0) * (ENNReal.ofReal
      (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))).toReal =
        aReal ω ^ 2 * D ω := by
    intro ω
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hD0 ω)]
    simp only [aReal, D, size]
    ring
  have hAAD : Integrable (fun ω => aReal ω ^ 2 * D ω) (percolationMeasure L β) := by
    simp_rw [← hΦe]
    exact integrable_toReal_of_lintegral_ne_top hΦm hΦ
  have hJ : ∫ ω, aReal ω ^ 2 * D ω ∂percolationMeasure L β = (∫⁻ ω, size (cluster ω 0) *
      (ENNReal.ofReal (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))
        ∂percolationMeasure L β).toReal := by
    simp_rw [← hΦe]
    exact integral_toReal hΦm (ae_lt_top' hΦm hΦ)
  have hZ : ∀ ω, (cluster ω 0).Finite → finLift (fun A : Finset (Fin 6 → ℤ) =>
      normalizedVolume L β (A : Set (Fin 6 → ℤ))) (cluster ω 0) = aReal ω / zetaReal L β := by
    intro ω hω
    simp only [finLift, hω, dite_true, normalizedVolume, Set.Finite.coe_toFinset, aReal]
  have hEg : volumeBiasedReal L β (finLift fun A : Finset (Fin 6 → ℤ) =>
      normalizedVolume L β (A : Set (Fin 6 → ℤ))) = 1 := by
    unfold volumeBiasedReal
    rw [div_eq_one_iff_eq hχ.ne']
    have h1 : ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * finLift (fun A : Finset (Fin 6 → ℤ) =>
        normalizedVolume L β (A : Set (Fin 6 → ℤ))) (cluster ω 0) ∂percolationMeasure L β =
        (volumeMoment L β 2).toReal / zetaReal L β := by
      calc _ = ∫ ω, aReal ω ^ 2 / zetaReal L β ∂percolationMeasure L β :=
            integral_congr_ae (hfinae.mono fun ω hω => by
              rw [hZ ω hω]
              simp only [aReal]
              ring)
        _ = _ := by rw [integral_div, hA2']
    rw [h1, hζ]
    field_simp
  simp only [vbCov, hmean, hEg]
  unfold volumeBiasedReal
  have hpt : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞).toReal * finLift (fun A : Finset (Fin 6 → ℤ) =>
        (attachRate L β 1 A - 1) * (normalizedVolume L β (A : Set (Fin 6 → ℤ)) - 1))
          (cluster ω 0) =
      (zetaReal L β)⁻¹ * (aReal ω ^ 2 * D ω) - aReal ω * D ω -
        (zetaReal L β)⁻¹ * aReal ω ^ 2 + aReal ω := by
    filter_upwards [hfinae] with ω hω
    have hz := hZ ω hω
    simp only [finLift, hω, dite_true, normalizedVolume, Set.Finite.coe_toFinset] at hz ⊢
    simp only [D, finLift, hω, dite_true, aReal, normalizedVolume,
      Set.Finite.coe_toFinset] at *
    ring
  rw [integral_congr_ae hpt]
  have hF1 : Integrable (fun ω => (zetaReal L β)⁻¹ * (aReal ω ^ 2 * D ω))
      (percolationMeasure L β) := hAAD.const_mul _
  have hF3 : Integrable (fun ω => (zetaReal L β)⁻¹ * aReal ω ^ 2) (percolationMeasure L β) :=
    hA2.const_mul _
  have hF12 : Integrable (fun ω => (zetaReal L β)⁻¹ * (aReal ω ^ 2 * D ω) - aReal ω * D ω)
      (percolationMeasure L β) := hF1.sub hAD
  have hF123 : Integrable (fun ω => (zetaReal L β)⁻¹ * (aReal ω ^ 2 * D ω) - aReal ω * D ω -
      (zetaReal L β)⁻¹ * aReal ω ^ 2) (percolationMeasure L β) := hF12.sub hF3
  rw [integral_add hF123 hA, integral_sub hF12 hF3,
    integral_sub hF1 hAD, integral_const_mul, integral_const_mul, hJ, hA2', hmean', hχint]
  rw [hζ]
  field_simp
  ring
theorem flowG_pos_of_normalization {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) : 0 < flowG L β := by
  have hnonneg : 0 ≤ flowG L β :=
    flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  apply lt_of_le_of_ne hnonneg
  intro hG
  have hrate : attachRate L β 1 = fun _ => 0 := by
    funext A
    rw [attachRate, ← hG]
    simp
  simp [hrate, finLift, volumeBiasedReal] at hmean
theorem vRate_of_pair_law {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hχd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    {m' : ℝ} (hm : HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal 2).toReal) m'
      (Ici 0) β)
    (hM : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
          (K.encard : ℝ≥0∞)) ≠ ⊤)
    (hmM : m' = 3 * (ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
          (K.encard : ℝ≥0∞))).toReal) :
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 < flowG L β := flowG_pos_of_normalization hβ hmean
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ1 : 1 ≤ zetaReal L β := one_le_zetaReal hβ'
  have hζ : zetaReal L β = (volumeMoment L β 2).toReal / chiReal L β := by
    simp [zetaReal, Real.toNNReal_coe, volumeMoment_two]
  have hm0 : 0 < (volumeMoment L β 2).toReal := by
    rw [hζ, one_le_div hχ] at hζ1
    exact hχ.trans_le hζ1
  set χ := chiReal L β with hχdef
  set m := (volumeMoment L β 2).toReal with hmdef
  set Φ := ∫⁻ ω, size (cluster ω 0) * (ENNReal.ofReal
        (finLift (attachRate L β 1) (cluster ω 0)) * size (cluster ω 0))
        ∂percolationMeasure L β with hΦdef
  have hsus : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hsus' : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hΦ : Φ ≠ ⊤ := by
    intro h
    apply hM
    have hVb : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
        (K.encard : ℝ≥0∞)) = ⊤ := by
      unfold volumeBiased
      change Φ / susceptibility L β = ⊤
      rw [h]
      exact ENNReal.top_div_of_ne_top hsus'
    rw [hVb, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  have hJ : vbCov L β (attachRate L β 1) (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) =
      Φ.toReal / m - 1 := vbCov_eq hβ hmean hΦ
  have hMval : (ENNReal.ofReal (flowG L β * χ ^ 2) *
        volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
          (K.encard : ℝ≥0∞))).toReal = flowG L β * χ * Φ.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hG.le (sq_nonneg _))]
    unfold volumeBiased
    change flowG L β * χ ^ 2 * (Φ / susceptibility L β).toReal = _
    rw [ENNReal.toReal_div, ← chiReal_coe, ← hχdef]
    field_simp
  rw [hMval] at hmM
  have hχ' := hχd.hasDerivWithinAt
  set χ' := derivWithin (chiReal L) (Ici 0) (β : ℝ) with hχ'def
  have hGdef : flowG L β = χ' / χ ^ 2 := rfl
  have hχ'pos : χ' ≠ 0 := by
    intro h
    rw [hGdef, h, zero_div] at hG
    exact lt_irrefl _ hG
  have hflow : flowV L = fun b => (volumeMoment L b.toNNReal 2).toReal / chiReal L b ^ 3 := by
    funext b
    show (volumeMoment L b.toNNReal 2).toReal / chiReal L b / chiReal L b ^ 2 = _
    rw [div_div]
    congr 1
    ring
  have hmβ : (volumeMoment L (β : ℝ).toNNReal 2).toReal = m := by simp [hmdef, Real.toNNReal_coe]
  have hV3 : HasDerivWithinAt
      (fun b => (volumeMoment L b.toNNReal 2).toReal / chiReal L b ^ 3)
      ((m' * chiReal L β ^ 3 - (volumeMoment L (β : ℝ).toNNReal 2).toReal *
        (((3 : ℕ) : ℝ) * chiReal L β ^ (3 - 1) * χ')) / (chiReal L β ^ 3) ^ 2)
      (Ici 0) (β : ℝ) := hm.div (hχ'.pow 3) (pow_ne_zero 3 hχ.ne')
  have hne : (volumeMoment L (β : ℝ).toNNReal 2).toReal / chiReal L β ^ 3 ≠ 0 := by
    rw [hmβ]
    positivity
  have hlog := hV3.log hne
  have hdiv : (3 - 1 : ℕ) = 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hflow]
    exact hlog.differentiableWithinAt
  · rw [hJ]
    unfold vRate
    rw [timeDeriv_eq _ β.coe_nonneg hβ', hflow, hlog.derivWithin
      (uniqueDiffOn_Ici 0 (β : ℝ) β.coe_nonneg), hGdef, hmβ, hmM, hGdef]
    simp only [← hχdef, hdiv]
    field_simp
    ring
end Z6.Auxiliary818

namespace Z6

open Z6.Auxiliary818

set_option linter.unusedVariables false in
theorem moment_generator_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_attachment_normalization : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
      HasDerivWithinAt (chiReal L)
        (rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B)).toReal
        (Set.Ici 0) β ∧
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
        clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)))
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
      (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) := by
  classical
  have _hBox := h_box_truncation; have _hUI := h_subcritical_uniform_integrability
  have hfinite (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) :=
    finite_moment_deriv h_merger_generator_deriv L k (boxSites n) (zero_boxSites n) ht
  obtain ⟨_, hχd, _, hmean, hA, hB⟩ := h_attachment_normalization L hL β hβ
  have hm2 := lattice_moment_deriv hL 2 (fun n t ht => hfinite 2 n t ht) hβ
  have hLF := latticeFlux_two hβ
  have hRA := hA (fun K => (K.encard : ℝ≥0∞))
  have hRB := hB (fun K => (K.encard : ℝ≥0∞)) (fun z K => by
    simp only [(add_left_injective z).encard_image])
  rw [hRA, hRB] at hLF
  set M := ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
    volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
      (K.encard : ℝ≥0∞)) with hMdef
  have hLF3 : latticeFlux L 2 β = 3 * M := by rw [hLF, ← add_one_mul 2 M, two_add_one_eq_three]
  have hMtop : M ≠ ⊤ := by
    intro h
    have := latticeFlux_lt_top hL 2 hβ
    rw [hLF3, h, ENNReal.mul_top (by simp)] at this
    exact lt_irrefl _ this
  have hmM : (latticeFlux L 2 β).toReal = 3 * M.toReal := by rw [hLF3, ENNReal.toReal_mul]; simp
  obtain ⟨hdiff, hv⟩ := vRate_of_pair_law hβ hmean hχd.differentiableWithinAt hm2 hMtop hmM
  refine ⟨fun k _ => ?_, hmean, hA, hB, hdiff, hv⟩
  rw [bracket_eq k hβ]
  refine ⟨ENNReal.mul_lt_top (by simp) (latticeFlux_lt_top hL k hβ), ?_⟩
  have e : (2 * latticeFlux L k β).toReal / 2 = (latticeFlux L k β).toReal := by
    rw [ENNReal.toReal_mul]
    simp
  rw [e]
  exact lattice_moment_deriv hL k (fun n t ht => hfinite k n t ht) hβ

end Z6
