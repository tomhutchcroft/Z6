module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.FlowVariables

/-!
# A small piece in a cycle with two coincident marks

The one-contact law records the two shapes and a pivotal distance jointly. This permits the
all-power tail estimate after one contact has been summed out.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1037

private abbrev Site := Fin 6 → ℤ
private abbrev Shape := Set Site
private abbrev Conf := Bond → Bool
private abbrev Label := Conf → Shape → Shape → Site → Site → ℝ≥0∞
private abbrev Marks := (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 1 → ℝ≥0∞)
private abbrev Atom := Finset Site × Finset Site × ℕ

variable {L r : ℕ} {β : ℝ≥0}
noncomputable section

private def row (L : ℕ) (f : Label) (ω : Conf) (A : Shape) :=
  ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A},
    (A.encard : ℝ≥0∞) * ∑' b : A, ∑' x : B.val,
      ENNReal.ofReal (interaction L (x.val - b.val)) * ∑' v : B.val, f ω A B x v

private def one (L : ℕ) (β : ℝ≥0) (f : Label) :=
  rootBracket L β (row L f) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private abbrev obs (L : ℕ) (β : ℝ≥0) (A B : Shape) (k : ℕ) : Marks :=
  (((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    (B.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)),
    fun _ => ENNReal.ofReal ((k : ℝ) / clockScale L β))

private def atObs (L : ℕ) (β : ℝ≥0) (f : Marks → ℝ≥0∞) : Label :=
  fun ω A B x v => f (obs L β A B (pivotalDist ω x v))

private def tag (t : Atom) : Label := fun ω A B x v =>
  if A = (t.1 : Shape) ∧ B = (t.2.1 : Shape) ∧ pivotalDist ω x v = t.2.2 then 1 else 0

private theorem tag_meas (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : Atom) :
    AEMeasurable (fun ω => row L (tag t) ω (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Site
  refine (aemeasurable_comp_cluster (F := row L (tag t)) hb fun A =>
    Auxiliary531.meas_inner_sum L (tag t) ?_ e he A).div measurable_encard_cluster.aemeasurable
  intro B x v y
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter ((measurableSet_cluster_eq y _).inter
    ((Auxiliary107.pivotalDist_measurable x v) (measurableSet_singleton _)))

private theorem expand_obs (L : ℕ) (β : ℝ≥0) (f : Marks → ℝ≥0∞) (ω : Conf)
    (hω : ∀ x, (cluster ω x).Finite) :
    row L (atObs L β f) ω (cluster ω 0) =
      ∑' t : Atom, row L (tag t) ω (cluster ω 0) * f (obs L β t.1 t.2.1 t.2.2) := by
  have h (B : Shape) (hB : B ∈ clusters ω) (x v : Site) :
      atObs L β f ω (cluster ω 0) B x v =
        ∑' t : Atom, tag t ω (cluster ω 0) B x v * f (obs L β t.1 t.2.1 t.2.2) := by
    obtain ⟨y, rfl⟩ := hB
    rw [tsum_eq_single ((hω 0).toFinset, (hω y).toFinset, pivotalDist ω x v)]
    · simp [tag, atObs]
    · rintro ⟨A,B,k⟩ ht
      have hn : ¬ (cluster ω 0 = (A : Shape) ∧ cluster ω y = (B : Shape) ∧
          pivotalDist ω x v = k) := by
        rintro ⟨ha,hb,rfl⟩
        exact ht (Prod.ext (Finset.coe_injective (ha.symm.trans (hω 0).coe_toFinset.symm))
          (Prod.ext (Finset.coe_injective (hb.symm.trans (hω y).coe_toFinset.symm)) rfl))
      simp [tag, hn]
  unfold row
  simp only [← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm (ι := Atom)]
  refine tsum_congr fun B => ?_
  simp only [h B.val B.property.1, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_comm (ι := Atom)]
  refine tsum_congr fun b => ?_
  rw [tsum_comm (ι := Atom)]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]

-- Subcriticality makes both cluster shapes finite almost surely.
private theorem joint (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ μ : Measure Marks, ∀ f : Marks → ℝ≥0∞,
      (∫⁻ p, f p ∂μ) = one L β (atObs L β f) := by
  let p (t : Atom) := obs L β t.1 t.2.1 t.2.2
  refine ⟨Measure.sum fun t => one L β (tag t) • Measure.dirac (p t), ?_⟩
  intro f
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, one, rootBracket,
    div_eq_mul_inv]
  simp_rw [mul_right_comm _ (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))⁻¹,
    ENNReal.tsum_mul_right]
  congr 1
  have hm := tag_meas hb
  simp only [div_eq_mul_inv] at hm
  simp_rw [← lintegral_mul_const'' _ (hm _)]
  rw [← lintegral_tsum (fun t => (hm t).mul_const (f (p t)))]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => ?_)
  dsimp only
  rw [expand_obs L β f ω hω, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun t => mul_right_comm _ _ _

private theorem shape_marginal (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ≥0∞) :
    one L β (fun _ A B _ _ => f A B) =
    rootBracket L β (fun ω A =>
      ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) :=
  congrArg (· / _) (Auxiliary530.one_const_eq_pair L β f)

-- selecting contact. Closing its incident bonds preserves the exterior count.
private theorem pivot_marginal (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : ℕ → ℝ≥0∞) :
    one L β (fun ω _ _ x v => f (pivotalDist ω x v)) =
      rootBracket L β (fun _ A => finLift (fun U : Finset Site =>
        (U.card : ℝ≥0∞) * ∫⁻ ω, ∑' B : clustersOff U ω, ∑' x : B.val,
          ENNReal.ofReal (attachWeight L U x) *
            ∑' v : B.val, f (pivotalDist (closeAt U ω) x v)
          ∂percolationMeasure L β) A) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  let Ψ (U : Finset Site) (η : Conf) :=
    ∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (attachWeight L U x) *
      ∑' v : cluster η x, f (pivotalDist η x v)
  have hm (U) : Measurable (Ψ U) :=
    Measurable.tsum fun x => measurable_const.mul
      (Auxiliary531.measurable_tsum_clusterSet x (fun η v => f (pivotalDist η x v))
        fun v => (measurable_of_countable f).comp (Auxiliary107.pivotalDist_measurable x v))
  unfold one rootBracket
  congr 1
  refine (Auxiliary530.lintegral_root_decomp hb (fun U _ h => cluster_conditioning_indep L β U 0 h)
    Ψ hm _ ?_).trans ?_
  swap
  · dsimp only
    rw [lintegral_comp_cluster_eq_tsum hb (fun A => finLift (fun U : Finset Site =>
        (U.card : ℝ≥0∞) * ∫⁻ ω, ∑' B : clustersOff U ω, ∑' x : B.val,
          ENNReal.ofReal (attachWeight L U x) *
            ∑' v : B.val, f (pivotalDist (closeAt U ω) x v)
          ∂percolationMeasure L β) A / (A.encard : ℝ≥0∞))]
    refine tsum_congr fun U => ?_
    by_cases hU : U = ∅
    · subst U
      have he : {ω : Conf | cluster ω 0 = (↑(∅ : Finset Site) : Shape)} = ∅ := by
        ext ω
        simp [(show (cluster ω 0).Nonempty from ⟨_, mem_cluster_self ω 0⟩).ne_empty]
      rw [he, measure_empty, zero_mul, zero_mul]
    have h0 : (U.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      mul_comm (U.card : ℝ≥0∞), ENNReal.mul_div_cancel_right h0 (by simp)]
    refine congrArg (_ * ·) (lintegral_congr fun ω => ?_)
    exact (Auxiliary49.tsum_clustersOff_vertices U ω (fun B x =>
      ENNReal.ofReal (attachWeight L U x) *
        ∑' v : B, f (pivotalDist (closeAt U ω) x v))).symm
  · intro ω U hU
    have h0 : ((U : Shape).encard : ℝ≥0∞) ≠ 0 := by
      rw [← hU]
      exact (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have ht : ((U : Shape).encard : ℝ≥0∞) ≠ ⊤ := by simp
    dsimp only [row]
    rw [hU, ENNReal.tsum_mul_left, mul_comm, ENNReal.mul_div_cancel_right h0 ht]
    let g (B : Shape) (x : Site) := ∑' v : B, f (pivotalDist ω x v)
    refine Eq.trans (tsum_congr_set_coe (fun B : Shape => ∑' b : (U : Shape), ∑' x : B,
        ENNReal.ofReal (interaction L (x.val - b.val)) * g B x)
      (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω U hU).symm) ?_
    simp_rw [Auxiliary530.sum_attach L U _ (g _)]
    rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun B x =>
      ENNReal.ofReal (attachWeight L U x) * g B x)]
    refine tsum_congr fun x => congrArg (_ * ·) (tsum_congr fun v => ?_)
    rw [Auxiliary530.pivotalDist_closeAt ω U hU x.property]

private def two (L : ℕ) (β : ℝ≥0) (g : Label) :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A},
      ∑' (_ : A) (_ : B.val) (x : Fin 2 → A) (y : Fin 2 → B.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          g ω A B (y 0) (y 1)) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

private theorem two_mono {g f : Label} (h : ∀ ω A B x v, g ω A B x v ≤ f ω A B x v) :
    two L β g ≤ two L β f := by
  apply ENNReal.div_le_div_right
  refine Auxiliary532.rb_mono _ _ fun ω A => tsum_le_tsum fun B =>
    tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun _ =>
      tsum_le_tsum fun y => mul_le_mul' le_rfl (h ω A B (y 0) (y 1))

private theorem two_scale (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Label) :
    two L β (fun ω A B x y => c * f ω A B x y) = c * two L β f := by
  unfold two
  simp only [mul_left_comm _ c, ENNReal.tsum_mul_left]
  rw [Auxiliary532.rb_const_mul _ _ _ hc, mul_div_assoc]

-- Above the retained-volume cutoff, one mark and k pivotal powers suffice.
-- The second contact becomes the single Y insertion in the tail estimate.
private def cost (k : ℕ) (R : ℝ≥0∞) (p : Marks) :=
  if R < p.1.1 then p.1.1 * (1 + p.2 0) ^ k else 0

private theorem poly (k : ℕ) {n a b c : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    (1 + ENNReal.ofReal (a / n)) ^ k ≤ 2 ^ k *
      ((1 + ENNReal.ofReal (b / n)) ^ k + (1 + ENNReal.ofReal (c / n)) ^ k) := by
  have hp := Auxiliary532.ofReal_poly_le (P := 1) k hn.le h ha hb hc
  simpa only [one_mul, ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + a / n),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + b / n),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + c / n),
    ENNReal.ofReal_add zero_le_one (div_nonneg ha hn.le),
    ENNReal.ofReal_add zero_le_one (div_nonneg hb hn.le),
    ENNReal.ofReal_add zero_le_one (div_nonneg hc hn.le), ENNReal.ofReal_one] using hp

private theorem cost_triangle (hn : 0 < clockScale L β) (k : ℕ) (R : ℝ≥0∞)
    (ω : Conf) (A B : Shape) (hB : B ∈ clusters ω)
    (x : Site) (hx : x ∈ B) (y : Site) (hy : y ∈ B) (v : Site) (hv : v ∈ B) :
    atObs L β (cost k R) ω A B x y ≤ 2 ^ k *
      (atObs L β (cost k R) ω A B x v + atObs L β (cost k R) ω A B y v) := by
  have he : B = cluster ω x := by
    obtain ⟨z, rfl⟩ := hB
    exact (cluster_eq_of_mem hx).symm
  have ht := Auxiliary532.pivotalDist_triangle (he ▸ hy : y ∈ cluster ω x) (he ▸ hv : v ∈ cluster ω x)
  dsimp only [atObs, cost, obs]
  split_ifs
  · rw [← mul_add, mul_left_comm ((2 : ℝ≥0∞)^k)]
    exact mul_le_mul' le_rfl (poly k hn (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast ht))
  · exact zero_le

private def tail (k : ℕ) (R : ℝ≥0∞) (G : ℝ) (p : Marks) :=
  let X := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ i, p.2 i
  if R < X then X ^ ((k + 1 : ℕ) : ℝ) * p.1.2.2 ^ (1 : ℝ) *
    ENNReal.ofReal (G⁻¹ ^ (0 : ℝ)) else 0

private theorem tail_point (k : ℕ) (R : ℝ≥0∞) (G : ℝ) (p : Marks) :
    p.1.2.2 * cost k R p ≤ tail k R G p := by
  let X := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ i, p.2 i
  have ha : p.1.1 ≤ X := by
    exact le_trans le_add_self (le_trans le_self_add (le_trans le_self_add le_self_add))
  have hd : 1 + p.2 0 ≤ X := add_le_add
    (le_trans le_self_add (le_trans le_self_add le_self_add))
    (Finset.single_le_sum (f := p.2) (fun _ _ => zero_le) (Finset.mem_univ _))
  unfold cost
  split_ifs with h
  · have hx : R < X := h.trans_le ha
    unfold tail
    dsimp only
    rw [ite_eq_left hx, ENNReal.rpow_natCast, ENNReal.rpow_one, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one, pow_succ', mul_comm p.1.2.2]
    exact mul_le_mul' (mul_le_mul' ha (pow_le_pow_left₀ zero_le hd k)) le_rfl
  · rw [mul_zero]
    exact zero_le

private theorem two_tail (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hn : 0 < clockScale L β) (k : ℕ) (R : ℝ≥0∞) (μ : Measure Marks)
    (hμ : ∀ f : Marks → ℝ≥0∞, (∫⁻ p, f p ∂μ) = one L β (atObs L β f)) :
    two L β (atObs L β (cost k R)) ≤
      (2 ^ k * 2) * ∫⁻ p, tail k R (flowG L β) p ∂μ := by
  refine (Auxiliary532.core L β _ _ hG hχ (2 ^ k) (by finiteness)
    _ (cost_triangle hn k R)).trans (mul_le_mul' le_rfl ?_)
  rw [hμ]
  exact Auxiliary531.one_mono L β _ _ _ fun ω A B x y =>
    tail_point k R _ (obs L β A B (pivotalDist ω x y))

private def switched (L : ℕ) (β : ℝ≥0) (k : ℕ) (g : Shape → Shape → ℝ≥0∞) : Label :=
  fun ω A B x y => ENNReal.ofReal (clockScale L β ^ k)⁻¹ *
    ((pivotalDist ω x y).choose k : ℝ≥0∞) *
    ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β B) * g A B

private def large (L : ℕ) (β : ℝ≥0) (d : ℝ) (A B : Shape) : ℝ≥0∞ :=
  if d⁻¹ < normalizedVolume L β A ∧ d ≤ normalizedVolume L β B then 1 else 0

private theorem choose_bound (k m : ℕ) {n : ℝ} (hn : 0 < n) :
    ENNReal.ofReal (n ^ k)⁻¹ * (m.choose k : ℝ≥0∞) ≤
      (1 + ENNReal.ofReal ((m : ℝ) / n)) ^ k := by
  refine le_trans ?_ (pow_le_pow_left₀ zero_le le_add_self k)
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (m : ℝ) / n), div_pow,
    ENNReal.ofReal_div_of_pos (pow_pos hn k), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm, ENNReal.ofReal_inv_of_pos (pow_pos hn k)]
  exact mul_le_mul' (by exact_mod_cast Nat.choose_le_pow m k) le_rfl

private theorem large_bound (hn : 0 < clockScale L β) (hz : 0 < zetaReal L β)
    (k : ℕ) {d : ℝ} (hd : 0 < d) :
    two L β (switched L β k (large L β d)) ≤
      ENNReal.ofReal d⁻¹ * two L β (atObs L β (cost k (ENNReal.ofReal d⁻¹))) := by
  rw [← two_scale _ ENNReal.ofReal_ne_top]
  refine two_mono fun ω A B x y => ?_
  unfold switched large
  split_ifs with h
  · let Z := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
    have hZ : ENNReal.ofReal (normalizedVolume L β A) ≤ Z := by
      rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz]
      exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _
    have ht : ENNReal.ofReal d⁻¹ < Z :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans (inv_pos.mpr hd) h.1) |>.mpr h.1).trans_le hZ
    have hv : ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β B) ≤
        ENNReal.ofReal d⁻¹ * Z := by
      rw [ENNReal.ofReal_div_of_pos (hd.trans_le h.2), div_eq_mul_inv, mul_comm,
        ENNReal.ofReal_inv_of_pos hd]
      exact mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h.2)) hZ
    rw [mul_one]
    change _ ≤ _ * (if ENNReal.ofReal d⁻¹ < Z then Z * _ else 0)
    rw [ite_eq_left ht, ← mul_assoc, mul_comm (ENNReal.ofReal d⁻¹ * Z)]
    exact mul_le_mul' (choose_bound _ _ hn) hv
  · rw [mul_zero]
    exact zero_le

private theorem tail_scalar {l γ C : ℝ} (k : ℕ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hγ : γ ≤ 1) (hc : 0 < C) :
    (ENNReal.ofReal l)⁻¹ * (ENNReal.ofReal (l ^ (γ / 64))⁻¹ *
      (2 ^ k * 2 * ENNReal.ofReal (C * l ^ (2 : ℝ)))) ≤
      ENNReal.ofReal ((2 ^ k * 2 * C) * l ^ (γ / 320)) := by
  have h : (2 : ℝ≥0∞) ^ k * 2 = ENNReal.ofReal ((2 : ℝ)^k * 2) := by
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]
  rw [h, ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 ^ k * 2 * C) * l ^ (2 + -(γ / 64) + -(1 : ℝ)) := by
      rw [Real.rpow_add hl, Real.rpow_add hl, Real.rpow_neg hl.le,
        Real.rpow_neg hl.le, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)) (by positivity)

private def dyad (d : ℝ) (j : ℕ) := (2 : ℝ) ^ (-(j : ℤ)) * d

private theorem cover {u d : ℝ} (hu : 0 < u) (hd : u ≤ d) :
    ∃ j : ℕ, dyad d j / 2 < u ∧ u ≤ dyad d j := by
  have he (j : ℕ) : dyad d j = (2 : ℝ)⁻¹ ^ j * d := by
    simp [dyad, zpow_neg, inv_pow]
  have hlim : Tendsto (dyad d) atTop (𝓝 0) := by
    simpa [he, funext he] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)).mul_const d
  have hex := (hlim.eventually (gt_mem_nhds hu)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz] at h
    exact hd.not_gt (by simpa [dyad] using h)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨j, ?_, le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))⟩
  have h : dyad d (Nat.find hex) < u := Nat.find_spec hex
  rw [hj, he, pow_succ] at h
  rw [he]
  linarith

private def band (L : ℕ) (β : ℝ≥0) (h : ℝ) (_ : Shape) (B : Shape) : ℝ≥0∞ :=
  if h / 2 < normalizedVolume L β B ∧ normalizedVolume L β B ≤ h then 1 else 0

private theorem band_eq (hl : 0 < flowLambda L β) (hn : 0 < clockScale L β)
    (k : ℕ) (h : ℝ) :
    (ENNReal.ofReal (flowLambda L β))⁻¹ * two L β (switched L β k (band L β h)) =
      two L β (fun ω A B x v =>
        if h / 2 < normalizedVolume L β B ∧ normalizedVolume L β B ≤ h then
          ((pivotalDist ω x v).choose k : ℝ≥0∞) *
            ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β B) else 0) /
        ENNReal.ofReal (flowLambda L β * clockScale L β ^ k) := by
  rw [ENNReal.ofReal_mul hl.le, ENNReal.div_eq_inv_mul, ENNReal.mul_inv, mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hn k), ← two_scale _ ENNReal.ofReal_ne_top]
  congr 2
  funext ω A B x v
  unfold switched band
  split_ifs <;> simp [mul_assoc]
  · exact Or.inr ENNReal.ofReal_ne_top
  · exact Or.inl ENNReal.ofReal_ne_top

variable [NeZero r]

private def cyc (L : ℕ) (β : ℝ≥0) (i : Fin r) (f : (Fin r → Shape) → ℝ≥0∞) :=
  rootBracket L β (fun ω K => ∑' q : cycleTuples r ω K, cycleWeight L q.val *
    (∏ j, ((q.val j).encard : ℝ≥0∞) ^ markVector [i,i] j) * f q.val) /
    ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^
      (((∑ j, markVector [i,i] j : ℕ) : ℤ) - 2))

open Auxiliary574 (anchored shapes tupleEvent rootFactor move)

omit [NeZero r] in
private theorem double_prod (i : Fin r) (q : Fin r → Shape) :
    (∏ j, ((q j).encard : ℝ≥0∞) ^ markVector [i,i] j) = ((q i).encard : ℝ≥0∞)^2 := by
  rw [Finset.prod_eq_single i]
  · simp [markVector]
  · intro j _ hj
    simp [markVector, Ne.symm hj]
  · simp

private theorem read_cycle (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin r) (f : (Fin r → Shape) → ℝ≥0∞) :
    cyc L β i f = anchored L β 0 (fun A => cycleWeight L (shapes A) *
      (A i).card ^ 2 * f (shapes A)) / ENNReal.ofReal (cycleUnitU L β r) := by
  cases r with
  | zero => exact isEmptyElim i
  | succ n =>
    unfold cyc
    simp only [sum_markVector, double_prod]
    rw [Auxiliary574.rootBracket_anchored hb (fun q => cycleWeight L q *
      ((q i).encard : ℝ≥0∞)^2 * f q)]
    simp [shapes]

omit [NeZero r] in
private def small (L : ℕ) (β : ℝ≥0) (u : ℝ) (q : Fin r → Shape) : ℝ≥0∞ :=
  if ∃ j, normalizedVolume L β (q j) < u then 1 else 0

private theorem rotate (hb : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin r) (u : ℝ) :
    cyc L β i (small L β u) = cyc L β (0 : Fin r) (small L β u) := by
  rw [read_cycle hb, read_cycle hb]
  congr 1
  let W (A : Fin r → Finset Site) := cycleWeight L (shapes A) * (A i).card ^ 2 *
    small L β u (shapes A)
  have hs (z : Site) (A) : W (move z A) = W A := by
    have he (j : Fin r) : (move z A j : Shape).encard = (A j : Shape).encard := by
      rw [Auxiliary574.move_coe, (add_left_injective z).encard_image]
    have hc : (move z A i).card = (A i).card := by simp [move]
    unfold W
    rw [Auxiliary574.cycle_move, hc]
    simp only [small, normalizedVolume, shapes, he]
    rfl
  rw [Auxiliary574.anchored_congr_root L β 0 i W hs]
  let e := Equiv.addRight i
  unfold anchored
  rw [← (e.symm.arrowCongr (Equiv.refl (Finset Site))).tsum_eq
    (fun A => percolationMeasure L β (tupleEvent A) *
      (cycleWeight L (shapes A) * (A 0).card ^ 2 * small L β u (shapes A)) * rootFactor 0 (A 0))]
  refine tsum_congr fun A => ?_
  have ht : tupleEvent (A ∘ e) = tupleEvent A := by
    have hi : Function.Injective (A ∘ e) ↔ Function.Injective A := by
      refine ⟨fun h => ?_, fun h => h.comp e.injective⟩
      simpa [Function.comp_def] using h.comp e.symm.injective
    ext ω
    exact and_congr (e.surjective.forall (p := fun j => (A j : Shape) ∈ clusters ω)).symm hi
  have hw : cycleWeight L (shapes (A ∘ e)) = cycleWeight L (shapes A) := by
    have hrot (j : Fin r) : e (finRotate r j) = finRotate r (e j) := by
      simp [e, finRotate_apply, add_right_comm]
    simp only [cycleWeight, shapes, Function.comp_apply, hrot]
    exact Equiv.prod_comp e (fun j => mergeRate L (A j) (A (finRotate r j)))
  have hu : small L β u (shapes (A ∘ e)) = small L β u (shapes A) := by
    unfold small
    exact if_congr (e.surjective.exists (p := fun j =>
      normalizedVolume L β (A j) < u)).symm rfl rfl
  change _ = percolationMeasure L β (tupleEvent (A ∘ e)) *
    (cycleWeight L (shapes (A ∘ e)) * (A (0+i)).card ^ 2 *
      small L β u (shapes (A ∘ e))) * rootFactor 0 (A (0+i))
  rw [ht, hw, hu, zero_add]

private def rest (q : Fin r → Shape) := ⋃ j : {j : Fin r // j ≠ 0}, q j

private def test (g : Shape → Shape → ℝ≥0∞) (q : Fin r → Shape) := g (q 0) (rest q)

private def middle (L : ℕ) (β : ℝ≥0) (u d : ℝ) (q : Fin r → Shape) : ℝ≥0∞ :=
  if (∃ j, normalizedVolume L β (q j) < u) ∧
    d ≤ normalizedVolume L β (rest q) ∧ normalizedVolume L β (q 0) ≤ d⁻¹ then 1 else 0

private theorem rest_pos (hr : 6 ≤ r) (hz : 0 < zetaReal L β)
    (A : Fin r → Finset Site) (h : (tupleEvent A).Nonempty) :
    0 < normalizedVolume L β (rest (shapes A)) := by
  obtain ⟨ω,hω⟩ := h
  let j : Fin r := ⟨1, by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]
  obtain ⟨x,hx⟩ := hω.1 j
  have hne : (rest (shapes A)).Nonempty := ⟨x, Set.mem_iUnion.mpr
    ⟨⟨j,hj⟩, show x ∈ (A j : Shape) from hx ▸ mem_cluster_self ω x⟩⟩
  have hf : (rest (shapes A)).Finite := Set.finite_iUnion fun i => (A i).finite_toSet
  apply div_pos _ hz
  apply ENNReal.toReal_pos
  · exact_mod_cast Set.encard_ne_zero.mpr hne
  · exact_mod_cast Set.encard_ne_top_iff.mpr hf

private theorem cover_point (q : Fin r → Shape) (u d : ℝ)
    (h : 0 < normalizedVolume L β (rest q)) :
    small L β u q ≤ middle L β u d q + test (large L β d) q +
      ∑' j, test (band L β (dyad d j)) q := by
  unfold small
  split_ifs with hs
  · by_cases hd : d ≤ normalizedVolume L β (rest q)
    · refine le_trans ?_ le_self_add
      rcases le_or_gt (normalizedVolume L β (q 0)) d⁻¹ with ha | ha
      · exact le_trans (by simp [middle, hs, hd, ha]) le_self_add
      · exact le_trans (by simp [test, large, hd, ha]) le_add_self
    · obtain ⟨j,hj⟩ := cover h (le_of_not_ge hd)
      refine le_trans ?_ le_add_self
      exact le_trans (by simp [test, band, hj]) (le_tsum
        (fun n => test (band L β (dyad d n)) q) j)
  · exact zero_le

-- Split before switching, while the small-piece test sees all the pieces.
private theorem split_cycle (hr : 6 ≤ r) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hz : 0 < zetaReal L β) (u d : ℝ) :
    cyc L β (0 : Fin r) (small L β u) ≤
      cyc L β (0 : Fin r) (middle L β u d) + cyc L β (0 : Fin r) (test (large L β d)) +
      ∑' j, cyc L β (0 : Fin r) (test (band L β (dyad d j))) := by
  simp only [read_cycle hb, anchored, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [tsum_comm (ι := ℕ), ← add_mul, ← add_mul, ← tsum_add, ← tsum_add]
  apply mul_le_mul_left
  refine tsum_le_tsum fun A => ?_
  by_cases he : (tupleEvent A).Nonempty
  · simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← add_mul, ← mul_add]
    gcongr
    exact cover_point _ _ _ (rest_pos hr hz A he)
  · simp [Set.not_nonempty_iff_eq_empty.mp he]

end
end Auxiliary1037

open Auxiliary1037

set_option linter.unusedVariables false in
/-- δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem small_cluster_double_marked_cycle_of_inputs
    (h_double_mark_cycle_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞),
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        cycle (markVector [0, 0])
            (fun q => g (q 0) (⋃ j : {j : Fin r // j ≠ 0}, q j)) =
          (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H _ _ _ y =>
            ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
              ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H))
    (h_small_closing_cluster_shells : ∀ (r : ℕ) (hr : 6 ≤ r) (he : Even r)
        (q : ℝ) (hq : 0 ≤ q) (γ' p₀ : ℝ) (hγ' : 0 < γ') (hp : 8 / γ' ≤ p₀)
        (hp₁ : 1 ≤ p₀)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let contacts := fun
                    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
                  rootBracket L β (fun ω A =>
                    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                      ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                          f ω A C v w (fun j => x j) (fun j => y j)) /
                    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
            let nχ := flowG L β * chiReal L β /
                  (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
            let lam := flowLambda L β
            let B := flowB L β
            let G := flowG L β
            let shell := fun h : ℝ =>
              contacts (fun ω A H _ _ _ y =>
                let Z := normalizedVolume L β H
                if h / 2 < Z ∧ Z ≤ h then
                  ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
                    ENNReal.ofReal (normalizedVolume L β A / Z) else 0) /
                  ENNReal.ofReal (lam * nχ ^ (r - 2))
            (∀ h > (0 : ℝ),
              rootBracket L β (fun ω A =>
                ∑' H : {H : Set (Fin 6 → ℤ) // H ∈ clusters ω ∧ H ≠ A},
                  if normalizedVolume L β H ≤ h then
                    (A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val) (v : H.val),
                      ENNReal.ofReal (interaction L (y.val - x.val) *
                        ((pivotalDist ω y v : ℝ) / nχ) ^ q) else 0) /
                  ENNReal.ofReal (G * chiReal L β ^ 2) ≤ ENNReal.ofReal (C * G⁻¹ * (B * Real.sqrt h) ^ q)
              ∧ shell h ≤ ENNReal.ofReal (C * lam ^ (-1 / p₀) * (B * G ^ (-1 / 4 : ℝ)) ^ (1 / p₀) *
                  B ^ (r - 2) * h ^ (((r : ℝ) - 4) / 2))) ∧
            (∑' j : ℕ, shell ((2 : ℝ) ^ (-(j : ℤ)) * lam ^ γ')) ≤
              ENNReal.ofReal (C * lam ^ (γ' / 5)))
    (h_double_marked_cycle_seeded_region : ∀ (r : ℕ) (inst : NeZero r) (hr : 6 ≤ r) (he : Even r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
        (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
                  rootBracket L β (fun ω K =>
                    ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                      (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                    ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
            let lam := flowLambda L β
            let ν := γ / 64
            let H := fun q : Fin r → Set (Fin 6 → ℤ) => ⋃ j : {j : Fin r // j ≠ 0}, q j
            let region := fun q : Fin r → Set (Fin 6 → ℤ) =>
              lam ^ ν ≤ normalizedVolume L β (H q) ∧ normalizedVolume L β (q 0) ≤ lam ^ (-ν)
            let small := fun q : Fin r → Set (Fin 6 → ℤ) => ∃ j, normalizedVolume L β (q j) < lam ^ γ
            let seeded := ∑ j : {j : Fin r // j ≠ 0},
              cycle (markVector [0, j.val])
                (fun q => if small q then 1 else 0)
            (∀ q, region q → ((q 0).encard : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (lam ^ (-ν - ν)) *
              ((q 0).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞)) ∧
            cycle (markVector [0, 0]) (fun q => if small q ∧ region q then 1 else 0) ≤
              ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ∧
            ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ≤ ENNReal.ofReal (C * lam ^ (γ / 32)))
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
        (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := G * χ / a
              let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
                rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
                  (A'.card : ℝ≥0∞) * ∫⁻ ω,
                    ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                      ENNReal.ofReal (attachWeight L A' x) *
                        ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                    ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
              let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
              ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
                (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
                (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f (p.2 k) ∂μ) =
                    marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
                (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                        if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                          Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                        else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (r : ℕ) [NeZero r] (hr : 6 ≤ r) (he : Even r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        ∀ i : Fin r, cycle (markVector [i, i])
          (fun q => if ∃ j, normalizedVolume L β (q j) < flowLambda L β ^ γ then 1 else 0) ≤
          ENNReal.ofReal (C * flowLambda L β ^ (γ / 320)) := by
  let ν := γ / 64
  let k := r - 2
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨Cs, hCs, Ns, hs⟩ := h_small_closing_cluster_shells r hr he 0 le_rfl ν
    (max (8 / ν) 1) hν (le_max_left _ _) (le_max_right _ _) δ M c₀ K K' hc₀ hc₁
  obtain ⟨Cm, hCm, Nm, hm⟩ := h_double_marked_cycle_seeded_region r inferInstance hr he γ
    hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨Ct, hCt, Nt, ht⟩ := h_pivotal_pair_all_power_tail 1 ((k + 1 : ℕ) : ℝ) 2 ν 1 0
    (by positivity) (by norm_num) hν zero_le_one le_rfl (Or.inr rfl) δ M c₀ K K' hc₀ hc₁ hδ
  refine ⟨Cm + 2 ^ k * 2 * Ct + Cs, by positivity,
    max (max Ns Nm) (max Nt (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T H β hb h0 hT
  have h1 : 1 ≤ L := by omega
  have hb0 : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (Auxiliary269.lambda_le_of_stopped h1 H hb h0 hT).1)
  have hn := Auxiliary710.clockScale_pos h1 hb0 hb
  obtain ⟨hl,hl1⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb h0 hT
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  let l := flowLambda L β
  let d := l ^ ν
  have hd : 0 < d := Real.rpow_pos_of_pos hl _
  have hswitch (g : Shape → Shape → ℝ≥0∞) :
      cyc L β (0 : Fin r) (test g) = (ENNReal.ofReal l)⁻¹ * two L β (switched L β k g) :=
    h_double_mark_cycle_switching L h1 β hb0 hb r inferInstance (by omega) g
  have hsmall : (∑' j, cyc L β (0 : Fin r) (test (band L β (dyad d j)))) ≤
      ENNReal.ofReal (Cs * l ^ (γ / 320)) := by
    rw [show γ / 320 = ν / 5 by unfold ν; ring]
    refine le_trans (le_of_eq (tsum_congr fun j => ?_)) (hs L (by omega) T H β hb h0 hT).2
    exact (hswitch (band L β (dyad d j))).trans (band_eq hl hn k (dyad d j))
  have hmiddle : cyc L β (0 : Fin r) (middle L β (l ^ γ) d) ≤
      ENNReal.ofReal (Cm * l ^ (γ / 320)) := by
    have h := (hm L (by omega) T H β hb h0 hT).2
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith : γ / 320 ≤ γ / 32)) hCm.le))
    unfold middle d
    rw [← Real.rpow_neg hl.le]
    exact h.1.trans h.2
  have hlarge : cyc L β (0 : Fin r) (test (large L β d)) ≤
      ENNReal.ofReal ((2 ^ k * 2 * Ct) * l ^ (γ / 320)) := by
    obtain ⟨μ,hμ⟩ := joint hb
    have htail : (∫⁻ p, tail k (ENNReal.ofReal d⁻¹) (flowG L β) p ∂μ) ≤
        ENNReal.ofReal (Ct * l ^ (2 : ℝ)) := by
      unfold d
      rw [← Real.rpow_neg hl.le]
      apply ht L (by omega) T H β hb h0 hT μ
      · intro f _
        rw [hμ]
        exact shape_marginal L β (fun A B => f (obs L β A B 0).1)
      · intro j f _
        rw [hμ]
        exact pivot_marginal hb (fun m => f (ENNReal.ofReal ((m : ℝ) / clockScale L β)))
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    rw [hswitch]
    refine le_trans ?_ (tail_scalar k hl hl1 hγ₁ hCt)
    exact mul_le_mul' le_rfl ((large_bound hn hz k hd).trans (mul_le_mul' le_rfl
      ((two_tail (Auxiliary243.flowG_pos h1 hb) hχ hn k _ μ hμ).trans (mul_le_mul' le_rfl htail))))
  intro cycle i
  change cyc L β i (small L β (l ^ γ)) ≤ _
  rw [rotate hb]
  refine (split_cycle hr hb hz (l ^ γ) d).trans
    ((add_le_add (add_le_add hmiddle hlarge) hsmall).trans_eq ?_)
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

end Z6
