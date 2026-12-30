module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoPointDerivPivotalAux
public import Z6.Proofs.ClockConnectionThinningInequality
public import Z6.Proofs.ClockThinningInequalityFreeBoxLimitAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import PercLib.Probability.MassTransport

/-!
# Free-box limit of the thinned connection: the pair loss

The displacement pair loss is the expectation of the squared merge rate of the clusters of `0` and
`x` (re-rooting by mass transport), and the box version converges to it by domination by the
squared cluster volume.
-/

@[expose] public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1019

section Copied
open Classical

theorem tsum_interaction_le_one (L : ℕ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L b) ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

theorem tsum_interaction_sub_le_one (L : ℕ) (a : Fin 6 → ℤ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L (b - a)) ≤ 1 :=
  ((Equiv.subRight a).tsum_eq (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L b))).trans_le
    (tsum_interaction_le_one L)

theorem mergeRate_le_encard (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  calc mergeRate L A B ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        refine le_trans ?_ (tsum_interaction_sub_le_one L a)
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
    _ = _ := by simp

/-- The site summand: zero when `y` and `y + z` share a cluster, else the squared merge rate. -/
noncomputable def dispTerm (L : ℕ) (z : Fin 6 → ℤ) (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    ℝ≥0∞ := by
  classical
  exact if cluster ω y = cluster ω (y + z) then 0
    else mergeRate L (cluster ω y) (cluster ω (y + z)) ^ 2

theorem measurable_dispTerm (L : ℕ) (z y : Fin 6 → ℤ) :
    Measurable fun ω => dispTerm L z ω y := by
  classical
  have hmr : Measurable fun ω : Bond → Bool =>
      mergeRate L (cluster ω y) (cluster ω (y + z)) :=
    (Auxiliary282.measurable_mergeRate L).comp
      ((Bridge.measurable_cluster y).prodMk (Bridge.measurable_cluster (y + z)))
  have hevent : {ω : Bond → Bool | cluster ω y = cluster ω (y + z)} =
      {ω | (y + z) ∈ cluster ω y} := by
    ext ω
    constructor
    · intro h
      change cluster ω y = cluster ω (y + z) at h
      change (y + z) ∈ cluster ω y
      rw [h]
      exact mem_cluster_self ω _
    · intro h
      change (y + z) ∈ cluster ω y at h
      change cluster ω y = cluster ω (y + z)
      exact (cluster_eq_of_mem h).symm
  have hm : MeasurableSet {ω : Bond → Bool | cluster ω y = cluster ω (y + z)} := by
    rw [hevent]
    exact Bridge.measurable_cluster y (measurableSet_mem _)
  unfold dispTerm
  exact Measurable.ite hm measurable_const (hmr.pow_const 2)

theorem disp_inner_eq (L : ℕ) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      mergeRate L (cluster ω 0) B ^ 2 *
        ∑' u : cluster ω 0, ∑' v : (B : Set (Fin 6 → ℤ)),
          if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0) =
      ∑' u : cluster ω 0, dispTerm L z ω u := by
  classical
  have h1 : ∀ (B : Set (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      (∑' v : B, if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0) =
        if u + z ∈ B then 1 else 0 := by
    intro B u
    rw [tsum_subtype B (fun v : Fin 6 → ℤ => if v - u = z then (1 : ℝ≥0∞) else 0)]
    rw [tsum_eq_single (u + z)]
    · by_cases h : u + z ∈ B <;> simp [Set.indicator, h]
    · intro v hv
      have : v - u ≠ z := fun h => hv (by rw [← h]; abel)
      simp [Set.indicator, this]
  simp_rw [h1]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  have hu : cluster ω u = cluster ω 0 := cluster_eq_of_mem (u.2)
  unfold dispTerm
  rw [hu]
  by_cases h : cluster ω (u + z) = cluster ω 0
  · simp only [h.symm, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun B => ?_
    have hB : (u + z : Fin 6 → ℤ) ∉ (B : Set (Fin 6 → ℤ)) := by
      intro hm
      obtain ⟨x, hx⟩ := B.2.1
      have := cluster_eq_of_mem (hx ▸ hm : u + z ∈ cluster ω x)
      exact B.2.2 (by rw [← hx, ← this, h])
    simp [hB]
  · simp only [show ¬ cluster ω 0 = cluster ω (u + z) from fun h' => h h'.symm, ↓reduceIte]
    rw [tsum_eq_single ⟨cluster ω (u + z), ⟨_, rfl⟩, h⟩]
    · simp [mem_cluster_self]
    · intro B hB
      have hB' : (u + z : Fin 6 → ℤ) ∉ (B : Set (Fin 6 → ℤ)) := by
        intro hm
        obtain ⟨x, hx⟩ := B.2.1
        have := cluster_eq_of_mem (hx ▸ hm : u + z ∈ cluster ω x)
        exact hB (Subtype.ext (by rw [← hx, ← this]))
      simp [hB']

theorem dispTerm_shift (L : ℕ) (z a : Fin 6 → ℤ) (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    dispTerm L z (shiftConfig a ω) (a + y) = dispTerm L z ω y := by
  classical
  have hi : Function.Injective (fun x : Fin 6 → ℤ => x + a) := add_left_injective a
  have e1 : cluster (shiftConfig a ω) (a + y) = (· + a) '' cluster ω y := by
    rw [add_comm a y, cluster_shiftConfig]
  have e2 : cluster (shiftConfig a ω) (a + y + z) = (· + a) '' cluster ω (y + z) := by
    rw [show a + y + z = y + z + a by abel, cluster_shiftConfig]
  unfold dispTerm
  rw [e1, e2, Auxiliary45.mergeRate_shift]
  simp only [hi.image_injective.eq_iff]

theorem lossPDisp_eq_lintegral_disp {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Fin 6 → ℤ) :
    lossPDisp L β z = ∫⁻ ω, dispTerm L z ω 0 ∂percolationMeasure L β := by
  classical
  let t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun ω x y =>
    if y ∈ cluster ω x then dispTerm L z ω y / ((cluster ω x).encard : ℝ≥0∞) else 0
  have ht : ∀ x y, Measurable fun ω => t ω x y := by
    intro x y
    exact Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem y))
      ((measurable_dispTerm L z y).div (Bridge.measurable_coe_encard.comp
        (Bridge.measurable_cluster x))) measurable_const
  have hinv : ∀ ω a x y, t (shiftConfig a ω) (a + x) (a + y) = t ω x y := by
    intro ω a x y
    have hi : Function.Injective (fun x : Fin 6 → ℤ => x + a) := add_left_injective a
    have e1 : cluster (shiftConfig a ω) (a + x) = (· + a) '' cluster ω x := by
      rw [add_comm a x, cluster_shiftConfig]
    have hmem : a + y ∈ (· + a) '' cluster ω x ↔ y ∈ cluster ω x := by
      rw [add_comm a y]
      exact hi.mem_set_image
    simp only [t, e1, hmem, dispTerm_shift, hi.encard_image]
  have h := PercLib.Probability.lintegral_mass_transport_add (fun a ω => shiftConfig a ω)
    (fun a => measurePreserving_shiftConfig L β a) t ht hinv
  have hout : ∀ ω, ∑' y, t ω 0 y = (∑' u : cluster ω 0, dispTerm L z ω u) /
      ((cluster ω 0).encard : ℝ≥0∞) := by
    intro ω
    simp only [t, div_eq_mul_inv]
    rw [← ENNReal.tsum_mul_right, tsum_subtype (cluster ω 0)
      (fun u => dispTerm L z ω u * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
    simp only [Set.indicator_apply]
  have hin : ∀ᵐ ω ∂percolationMeasure L β, ∑' x, t ω x 0 = dispTerm L z ω 0 := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have : ∀ x, t ω x 0 = (cluster ω 0).indicator
        (fun _ => dispTerm L z ω 0 / ((cluster ω 0).encard : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ cluster ω 0
      · have hx' : 0 ∈ cluster ω x := (mem_cluster_comm ω 0 x).1 hx
        simp only [t, hx, Set.indicator_of_mem, cluster_eq_of_mem hx, mem_cluster_self, ↓reduceIte]
      · have hx' : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω 0 x).2 h)
        simp only [t, hx', hx, Set.indicator_of_notMem, ↓reduceIte, not_false_eq_true]
    simp_rw [this]
    rw [← tsum_subtype (cluster ω 0) (fun _ => dispTerm L z ω 0 / ((cluster ω 0).encard : ℝ≥0∞)),
      ENNReal.tsum_set_const]
    exact ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hfin
  have hroot : lossPDisp L β z = ∫⁻ ω, (∑' u : cluster ω 0, dispTerm L z ω u) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β := by
    unfold lossPDisp rootBracket
    exact lintegral_congr fun ω => by beta_reduce; rw [disp_inner_eq]
  rw [hroot]
  calc _ = ∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β :=
        lintegral_congr fun ω => (hout ω).symm
    _ = ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := h
    _ = _ := lintegral_congr_ae hin

open Classical in
/-- The integrand of the pair loss at `x`: the squared merge rate of the clusters of `0` and `x`
when they differ. -/
noncomputable def lossInt (L : ℕ) (x : Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  if cluster ω 0 ≠ cluster ω x then mergeRate L (cluster ω 0) (cluster ω x) ^ 2 else 0

theorem lossInt_eq_disp (L : ℕ) (x : Site) (ω : Bond → Bool) :
    lossInt L x ω = dispTerm L x ω 0 := by
  classical
  unfold lossInt dispTerm
  simp only [zero_add, ne_eq]
  by_cases h : cluster ω 0 = cluster ω x <;> simp [h]

theorem measurable_lossInt (L : ℕ) (x : Site) : Measurable (lossInt L x) := by
  have : lossInt L x = fun ω => dispTerm L x ω 0 := funext (lossInt_eq_disp L x)
  rw [this]
  exact measurable_dispTerm L x 0

theorem lossInt_le (L : ℕ) (x : Site) (ω : Bond → Bool) :
    lossInt L x ω ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 2 := by
  classical
  unfold lossInt
  split_ifs
  · exact pow_le_pow_left' (mergeRate_le_encard L _ _) 2
  · exact bot_le

theorem lossPDisp_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    lossPDisp L β x = ∫⁻ ω, lossInt L x ω ∂percolationMeasure L β := by
  rw [lossPDisp_eq_lintegral_disp hβ]
  exact lintegral_congr fun ω => (lossInt_eq_disp L x ω).symm

open Classical in
/-- The box version of the loss integrand, as a function of the truncated configuration. -/
noncomputable def boxH (L m : ℕ) (x : Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  if (∀ i, |x i| ≤ (m : ℤ)) then lossInt L x ω else 0

theorem measurable_boxH (L m : ℕ) (x : Site) : Measurable (boxH L m x) := by
  classical
  by_cases h : ∀ i, |x i| ≤ (m : ℤ)
  · have : boxH L m x = lossInt L x := by
      funext ω; simp [boxH, h]
    rw [this]
    exact measurable_lossInt L x
  · have : boxH L m x = fun _ => 0 := by
      funext ω; simp [boxH, h]
    rw [this]
    exact measurable_const

theorem boxH_le (L m : ℕ) (x : Site) (ω : Bond → Bool) :
    boxH L m x ω ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 2 := by
  classical
  unfold boxH
  split_ifs
  · exact lossInt_le L x ω
  · exact bot_le

/-- The box loss integrand. -/
noncomputable def boxInt (L m : ℕ) (x : Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  boxH L m x (Auxiliary817.tr m ω)

theorem measurable_boxInt (L m : ℕ) (x : Site) : Measurable (boxInt L m x) :=
  (measurable_boxH L m x).comp (measurable_tr m)

theorem boxInt_le (L m : ℕ) (x : Site) (ω : Bond → Bool) :
    boxInt L m x ω ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 2 :=
  (boxH_le L m x _).trans (pow_le_pow_left' (ENat.toENNReal_le.mpr
    (Set.encard_le_encard (cluster_mono (Auxiliary817.tr_le m ω) 0))) 2)

theorem ae_encard_cluster_at_ne_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    ∀ᵐ ω ∂percolationMeasure L β, ((cluster ω x).encard : ℝ≥0∞) ≠ ⊤ := by
  have h := lintegral_cluster_add L β 0 x (fun C => (C.encard : ℝ≥0∞))
  simp only [zero_add, (add_left_injective x).encard_image] at h
  have h1 : ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ := by
    rw [h]
    have := (volumeMoment_lt_top hβ 1).ne
    simpa [volumeMoment] using this
  exact (ae_lt_top (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)) h1).mono
    fun _ h => h.ne

theorem finite_of_encard_enn_ne_top {A : Set Site} (h : (A.encard : ℝ≥0∞) ≠ ⊤) : A.Finite := by
  by_contra hA
  exact h (by simp [Set.encard_eq_top_iff.mpr hA])

theorem tendsto_boxInt {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    Tendsto (fun m : ℕ => ∫⁻ ω, boxInt L m x ω ∂percolationMeasure L β) atTop
      (𝓝 (∫⁻ ω, lossInt L x ω ∂percolationMeasure L β)) := by
  refine tendsto_lintegral_of_dominated_convergence
    (fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2) (fun m => measurable_boxInt L m x)
    (fun m => ae_of_all _ fun ω => boxInt_le L m x ω) ?_ ?_
  · have := (volumeMoment_lt_top hβ 2).ne
    simpa [volumeMoment] using this
  · filter_upwards [ae_encard_cluster_ne_top hβ, ae_encard_cluster_at_ne_top hβ x] with ω h0 hx
    obtain ⟨N0, hN0⟩ := exists_box_of_finite (finite_of_encard_enn_ne_top h0)
    obtain ⟨N1, hN1⟩ := exists_box_of_finite (finite_of_encard_enn_ne_top hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max N0 N1)] with m hm
    have hxi : ∀ i, |x i| ≤ (m : ℤ) := hN1 m (le_trans (le_max_right _ _) hm) x
      (mem_cluster_self ω x)
    have hb : boxInt L m x ω = lossInt L x (Auxiliary817.tr m ω) := by simp [boxInt, boxH, hxi]
    rw [hb]
    unfold lossInt
    rw [cluster_tr_eq (hN0 m (le_trans (le_max_left _ _) hm)),
      cluster_tr_eq (hN1 m (le_trans (le_max_right _ _) hm))]

theorem lintegral_tr_eq_sum (L m : ℕ) (b : ℝ≥0) (H : (Bond → Bool) → ℝ≥0∞) :
    ∫⁻ ω, H (Auxiliary817.tr m ω) ∂percolationMeasure L b =
      ∑ η : Auxiliary687.active L m → Bool,
        ENNReal.ofReal (Auxiliary687.weight L (b : ℝ) η) * H (Auxiliary687.extend η) := by
  have hm := Finset.measurable_restrict (Auxiliary687.active L m) (X := fun _ => Bool)
  have he : (fun ω => H (Auxiliary817.tr m ω)) =ᶠ[ae (percolationMeasure L b)]
      (fun ω => H (Auxiliary687.extend ((Auxiliary687.active L m).restrict ω))) := by
    filter_upwards [Auxiliary687.tr_ae L m b] with ω h
    rw [h]
  rw [lintegral_congr_ae he,
    ← lintegral_map (measurable_of_countable (fun η : Auxiliary687.active L m → Bool => H (Auxiliary687.extend η)))
      hm, lintegral_fintype]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hl : (((percolationMeasure L b).map (Auxiliary687.active L m).restrict) {η}).toReal =
      Auxiliary687.weight L (b : ℝ) η := Auxiliary687.law L m b η
  have : ((percolationMeasure L b).map (Auxiliary687.active L m).restrict) {η} =
      ENNReal.ofReal (Auxiliary687.weight L (b : ℝ) η) := by
    rw [← hl, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [this, mul_comm]

theorem measurable_boxIntegral (L m : ℕ) (H : (Bond → Bool) → ℝ≥0∞) :
    Measurable fun r : ℝ => (∫⁻ ω, H (Auxiliary817.tr m ω) ∂percolationMeasure L r.toNNReal).toReal := by
  have h : (fun r : ℝ => (∫⁻ ω, H (Auxiliary817.tr m ω) ∂percolationMeasure L r.toNNReal).toReal) =
      fun r : ℝ => (∑ η : Auxiliary687.active L m → Bool,
        ENNReal.ofReal (Auxiliary687.weight L ((r.toNNReal : ℝ≥0) : ℝ) η) * H (Auxiliary687.extend η)).toReal := by
    funext r
    rw [lintegral_tr_eq_sum]
  rw [h]
  refine Measurable.ennreal_toReal (Finset.measurable_sum _ fun η _ => ?_)
  have hc : Continuous fun r : ℝ => Auxiliary687.weight L ((r.toNNReal : ℝ≥0) : ℝ) η := by
    have h1 : Continuous fun t : ℝ => Auxiliary687.weight L t η :=
      continuous_iff_continuousAt.2 fun t => (Auxiliary687.weight_deriv L η t).continuousAt
    exact h1.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  exact (ENNReal.measurable_ofReal.comp hc.measurable).mul_const _

end Copied

/-! ### The closed-pivotal series -/

theorem tsum_term_bounds {L : ℕ} (hL : 1 ≤ L) {γ' : ℝ≥0}
    (hγ' : (γ' : ℝ≥0∞) < criticalIntensity L) {b : ℝ≥0} (hb : b ≤ γ') (x : Site)
    (E : Bond → Set (Bond → Bool))
    (hE : ∀ a c (hac : ¬ (s(a, c)).IsDiag), E ⟨s(a, c), hac⟩ ⊆ Auxiliary817.D x a c ∪ Auxiliary817.D x c a) :
    0 ≤ ∑' e : Bond, bondRate L e * (percolationMeasure L b (E e)).toReal ∧
      ∑' e : Bond, bondRate L e * (percolationMeasure L b (E e)).toReal ≤
        ∑' e : Bond, (Auxiliary817.Mfun L γ' x e).toReal := by
  have hle := fun e => Auxiliary817.term_le L hb x E hE e
  have hnn : ∀ e : Bond, 0 ≤ bondRate L e * (percolationMeasure L b (E e)).toReal :=
    fun e => mul_nonneg (Auxiliary817.bondRate_nonneg L e) ENNReal.toReal_nonneg
  have hM := Auxiliary817.summable_Mfun hL hγ' x
  have hs : Summable fun e : Bond => bondRate L e * (percolationMeasure L b (E e)).toReal :=
    Summable.of_nonneg_of_le hnn hle hM
  exact ⟨tsum_nonneg hnn, hs.tsum_le_tsum hle hM⟩

theorem gT_bounds {L : ℕ} (hL : 1 ≤ L) {γ' : ℝ≥0}
    (hγ' : (γ' : ℝ≥0∞) < criticalIntensity L) (x : Site) (m : ℕ) {r : ℝ}
    (hr : r ≤ γ') :
    0 ≤ Auxiliary817.gT L x m r ∧ Auxiliary817.gT L x m r ≤ ∑' e : Bond, (Auxiliary817.Mfun L γ' x e).toReal :=
  tsum_term_bounds hL hγ' (Real.toNNReal_le_iff_le_coe.2 hr) x (Auxiliary817.Pn m x)
    (fun a c hac => Auxiliary817.pn_sub_D m x a c hac)

theorem gL_bounds {L : ℕ} (hL : 1 ≤ L) {γ' : ℝ≥0}
    (hγ' : (γ' : ℝ≥0∞) < criticalIntensity L) (x : Site) {r : ℝ}
    (hr : r ≤ γ') :
    0 ≤ Auxiliary817.gL L x r ∧ Auxiliary817.gL L x r ≤ ∑' e : Bond, (Auxiliary817.Mfun L γ' x e).toReal :=
  tsum_term_bounds hL hγ' (Real.toNNReal_le_iff_le_coe.2 hr) x (Auxiliary817.Pv x)
    (fun a c hac => Auxiliary817.pv_sub_D x a c hac)

theorem hasDerivWithinAt_twoPoint {L : ℕ} (hL : 1 ≤ L) {γ' : ℝ≥0}
    (hγ' : (γ' : ℝ≥0∞) < criticalIntensity L) (x : Site) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h3 : ∀ β' : ℝ≥0, β' ≤ γ' → ∀ n : ℕ,
      percolationMeasure L β' {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < γ') :
    HasDerivWithinAt (fun t : ℝ => (twoPoint L t.toNNReal x).toReal) (Auxiliary817.gL L x r)
      (Set.Ici 0) r ∧
    Tendsto (fun m : ℕ => Auxiliary817.gT L x m r) atTop (𝓝 (Auxiliary817.gL L x r)) := by
  obtain ⟨N0, hN0⟩ := Auxiliary817.exists_nat_bound x
  have hunif := Auxiliary817.uniform_g hL hγ' x hc hC h3 N0 hN0
  refine ⟨?_, ?_⟩
  · exact Auxiliary817.hasDerivWithinAt_of_uniform
      (fun m => Auxiliary817.fT L x (m + N0)) (fun m => Auxiliary817.gT L x (m + N0))
      (fun t => (twoPoint L t.toNNReal x).toReal) (Auxiliary817.gL L x)
      (γ := (γ' : ℝ)) (β := r) hr0 hr
      (fun m b hb => Auxiliary817.russo_trunc L x (m + N0) hb)
      (fun b _ => Auxiliary817.tendsto_fT L x N0 b) hunif
  · rw [← tendsto_add_atTop_iff_nat N0, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := hunif (ε / 2) (by positivity)
    refine ⟨M, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact (hM m hm r hr0 hr.le).trans_lt (by linarith)

end Auxiliary1019
end Z6
