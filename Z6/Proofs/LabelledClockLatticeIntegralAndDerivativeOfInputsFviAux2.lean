module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Proofs.MomentGeneratorAux
public import Z6.Assembly.BoxTruncation
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
public import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.TwoPoint
import Z6.Foundations.CovarianceSign
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Combinatorics.PivotalMonotone

/-!
# Box-to-lattice machinery for the labelled clock identity

Shared tools for the seven box-to-lattice limits of the labelled clock identity:

* locality of the free-box window: the deleted cluster of a root is the same in the window and on
the lattice once the lattice cluster lies in the window;
* uniform exit bounds: below `β_c` the weighted probability that the cluster of any root leaves
  the sup-ball of radius `R` about it tends to `0` uniformly on `[0, β₂]`;
* the window two-point function tends to `twoPointOff`, uniformly on `[0, β₂]`;
* the uniform free-box average: a family indexed by the translated box converges uniformly once it
converges uniformly along finite sets.
-/

open Filter MeasureTheory
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### Locality of the free-box window -/

/-- Deleting a finite set lowers a configuration. -/
theorem closeAt_le_self' (U : Finset Site) (ω : Bond → Bool) : closeAt U ω ≤ ω := by
  classical
  intro e
  unfold closeAt
  split <;> simp

theorem window_closeAt_comm (S U : Finset Site) (ω : Bond → Bool) :
    Auxiliary818.window S (closeAt U ω) = closeAt U (Auxiliary818.window S ω) := by
  classical
  funext e
  by_cases hS : ∀ z ∈ e.val, z ∈ S <;> by_cases hU : ∃ z ∈ U, z ∈ e.val <;>
    simp [Auxiliary818.window, closeAt, hS, hU]

/-- The deleted cluster in the window is contained in the lattice deleted cluster. -/
theorem clusterOff_window_subset (S U : Finset Site) (ω : Bond → Bool) (x : Site) :
    clusterOff U (Auxiliary818.window S ω) x ⊆ clusterOff U ω x := by
  rintro y ⟨hx, hy⟩
  exact ⟨hx, cluster_mono (monotone_closeAt U (Auxiliary818.window_le S ω)) x hy⟩

/-- The deleted cluster in the window is the lattice deleted cluster once the lattice cluster lies in
the window. -/
theorem clusterOff_window_eq (S U : Finset Site) (ω : Bond → Bool) (x : Site)
    (hS : cluster ω x ⊆ (S : Set Site)) :
    clusterOff U (Auxiliary818.window S ω) x = clusterOff U ω x := by
  by_cases hx : x ∈ U
  · simp [clusterOff_of_mem hx]
  · rw [clusterOff_of_notMem hx, clusterOff_of_notMem hx, ← window_closeAt_comm]
    exact Auxiliary818.cluster_window_eq S _ x ((cluster_mono (closeAt_le_self' U ω) x).trans hS)

/-! ### Exits from sup-balls -/

/-- The cluster of `x` leaves the sup-ball of radius `R` about `x`. -/
def exitSet (x : Site) (R : ℕ) : Set (Bond → Bool) :=
  {ω | ∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|}

/-- The sup-ball of radius `R` about `x`. -/
def supBall (x : Site) (R : ℕ) : Finset Site :=
  Finset.Icc (fun i => x i - R) (fun i => x i + R)

theorem mem_supBall {x y : Site} {R : ℕ} : y ∈ supBall x R ↔ ∀ i, |y i - x i| ≤ R := by
  simp only [supBall, Finset.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact abs_le.mpr ⟨by linarith [h1 i], by linarith [h2 i]⟩
  · intro h
    exact ⟨fun i => by linarith [(abs_le.mp (h i)).1],
      fun i => by linarith [(abs_le.mp (h i)).2]⟩

theorem cluster_subset_supBall {ω : Bond → Bool} {x : Site} {R : ℕ} (h : ω ∉ exitSet x R) :
    cluster ω x ⊆ (supBall x R : Set Site) := by
  intro y hy
  rw [Finset.mem_coe, mem_supBall]
  intro i
  by_contra hc
  exact h ⟨y, hy, i, lt_of_not_ge hc⟩

theorem cluster_shift_root (x : Site) (ω : Bond → Bool) :
    cluster (shiftConfig x ω) x = (· + x) '' cluster ω 0 := by
  simpa using cluster_shiftConfig x ω 0

/-- Translation of a cluster functional from the root `x` to the origin. -/
theorem lintegral_cluster_translate (L : ℕ) (β : ℝ≥0) (x : Site)
    (Φ : Set Site → ℝ≥0∞) (hΦ : ∀ K, Φ ((· + x) '' K) = Φ K) :
    ∫⁻ ω, Φ (cluster ω x) ∂percolationMeasure L β =
      ∫⁻ ω, Φ (cluster ω 0) ∂percolationMeasure L β := by
  have h := lintegral_cluster_add L β 0 x Φ
  simp only [zero_add] at h
  rw [h]
  exact lintegral_congr fun ω => hΦ _

/-- The weighted exit integral at the root `x` is the one at the origin. -/
theorem setLIntegral_exit_translate (L : ℕ) (β : ℝ≥0) (x : Site) (R k : ℕ) :
    ∫⁻ ω in exitSet x R, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β =
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
  have hmp := measurePreserving_shiftConfig L β x
  rw [← hmp.setLIntegral_comp_preimage_emb (shiftConfig x).measurableEmbedding]
  have hpre : shiftConfig x ⁻¹' exitSet x R =
      {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|} := by
    ext ω
    simp only [Set.mem_preimage, exitSet, Set.mem_ofPred_eq, cluster_shift_root,
      Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, i, hi⟩
      exact ⟨y, hy, i, by simpa using hi⟩
    · rintro ⟨y, hy, i, hi⟩
      exact ⟨y + x, ⟨y, hy, rfl⟩, i, by simpa using hi⟩
  rw [hpre]
  refine setLIntegral_congr_fun_ae ?_ (ae_of_all _ fun ω _ => ?_)
  · have hK : {K : Set Site | ∃ y ∈ K, ∃ i, (R : ℤ) < |y i|} =
        ⋃ y : Site, ⋃ (_ : ∃ i, (R : ℤ) < |y i|), {K | y ∈ K} := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, h, hy⟩, fun ⟨y, h, hy⟩ => ⟨y, hy, h⟩⟩
    have hm : MeasurableSet {K : Set Site | ∃ y ∈ K, ∃ i, (R : ℤ) < |y i|} := by
      rw [hK]
      exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => measurableSet_mem y
    exact (Bridge.measurable_cluster 0) hm
  · rw [cluster_shift_root, (add_left_injective x).encard_image]

/-- **Uniform exit bound.** Below `β_c`, the weighted probability that the cluster of a root leaves
the sup-ball of radius `R` about it is small for large `R`, uniformly in the root and in `β ∈ [0,
β₂]`. -/
theorem uniform_exit {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R, R₀ ≤ R → ∀ β ≤ β₂, ∀ x : Site,
      ∫⁻ ω in exitSet x R, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β ≤ ε := by
  obtain ⟨-, -, h3⟩ := box_truncation L
  obtain ⟨R₀, hR₀⟩ := (ENNReal.tendsto_atTop_zero.mp (h3 β₂ hβ₂ k)) ε hε
  refine ⟨R₀, fun R hR β hβ x => ?_⟩
  rw [setLIntegral_exit_translate]
  exact le_trans (le_iSup₂ (f := fun (β : ℝ≥0) (_ : β ≤ β₂) =>
    ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
      ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) β hβ) (hR₀ R hR)

/-- The exit probability, uniformly small. -/
theorem uniform_exit_prob {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R, R₀ ≤ R → ∀ β ≤ β₂, ∀ x : Site,
      percolationMeasure L β (exitSet x R) ≤ ε := by
  obtain ⟨R₀, h⟩ := uniform_exit hβ₂ 0 hε
  refine ⟨R₀, fun R hR β hβ x => ?_⟩
  have := h R hR β hβ x
  simpa only [pow_zero, setLIntegral_const, one_mul] using this

/-! ### The window two-point function -/

/-! ### The uniform free-box average -/

/-- **Uniform free-box average.** A family of values indexed by finite windows, converging uniformly
on `s` along finite windows with a uniform bound, has box averages over the translated boxes
converging uniformly on `s`. The window may depend on the whole translated box, not only on an
explored set. -/
theorem uniform_box_average {α : Type*} {s : Set α} (f : α → Finset Site → ℂ) (v : α → ℂ)
    (M : ℝ) (hM : ∀ t ∈ s, ∀ D, ‖f t D - v t‖ ≤ M)
    (hf : TendstoUniformlyOn (fun D t => f t D) v atTop s) :
    TendstoUniformlyOn (fun (n : ℕ) t =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℂ))⁻¹ *
          ∑ r ∈ Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ)),
            f t ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).image (· - r)))
      v atTop s := by
  let g (D : Finset Site) : ℝ := ⨆ t : s, ‖f t D - v t‖
  have hbdd (D : Finset Site) : BddAbove (Set.range fun t : s => ‖f t D - v t‖) :=
    ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t t.2 D⟩
  have hgle (D : Finset Site) (t : α) (ht : t ∈ s) : ‖f t D - v t‖ ≤ g D :=
    le_ciSup (f := fun t : s => ‖f t D - v t‖) (hbdd D) ⟨t, ht⟩
  have hg0 (D : Finset Site) : 0 ≤ g D := Real.iSup_nonneg fun _ => norm_nonneg _
  have hgM (D : Finset Site) : |g D - 0| ≤ max M 0 := by
    rw [sub_zero, abs_of_nonneg (hg0 D)]
    exact Real.iSup_le (fun t => (hM t t.2 D).trans (le_max_left _ _)) (le_max_right _ _)
  have hg : Tendsto g atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε)] with D hD
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 D)]
    refine lt_of_le_of_lt (Real.iSup_le (fun t => ?_) (half_pos hε).le) (half_lt_self hε)
    have := hD t t.2
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le
  obtain ⟨-, hface, -⟩ := box_truncation 0
  have hn := Auxiliary839.box_mean_transfer 0 g 0 (max M 0) hg hgM hface
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hn ε hε] with n hn t ht
  set K := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ) with hK
  have h0 : (0 : Site) ∈ K := by
    simp [K, Finset.mem_Icc, Pi.le_def]
  have hc : (K.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨0, h0⟩)
  have hcr : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hsum : 0 ≤ ∑ r ∈ K, g (K.image (· - r)) := Finset.sum_nonneg fun _ _ => hg0 _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum hcr.le)] at hn
  rw [dist_eq_norm]
  calc ‖v t - (K.card : ℂ)⁻¹ * ∑ r ∈ K, f t (K.image (· - r))‖
      = ‖(K.card : ℂ)⁻¹ * ∑ r ∈ K, (f t (K.image (· - r)) - v t)‖ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hc, one_mul, norm_sub_rev]
    _ ≤ (K.card : ℝ)⁻¹ * ∑ r ∈ K, g (K.image (· - r)) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hgle _ t ht)
    _ < ε := by rwa [inv_mul_eq_div]

/-! ### Sums of connection probabilities -/

/-- The sum over sites of the probabilities that a random set contains them is the expected
cardinality. -/
theorem tsum_measure_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Ω → Set Site)
    (hS : ∀ z, MeasurableSet {ω | z ∈ S ω}) :
    ∑' z, μ {ω | z ∈ S ω} = ∫⁻ ω, ((S ω).encard : ℝ≥0∞) ∂μ := by
  classical
  have h1 (z : Site) : μ {ω | z ∈ S ω} = ∫⁻ ω, (if z ∈ S ω then 1 else 0) ∂μ := by
    rw [← lintegral_indicator_one (hS z)]
    rfl
  simp_rw [h1]
  rw [← lintegral_tsum fun z => (Measurable.ite (hS z) measurable_const
    measurable_const).aemeasurable]
  congr 1
  funext ω
  rw [← ENNReal.tsum_set_one, tsum_subtype (S ω) (fun _ => (1 : ℝ≥0∞))]
  rfl

/-- The double sum of the probabilities that two random sets contain two sites is the
expected product of the cardinalities. -/
theorem tsum_tsum_measure_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S T : Ω → Set Site) (hS : ∀ z, MeasurableSet {ω | z ∈ S ω})
    (hT : ∀ z, MeasurableSet {ω | z ∈ T ω}) :
    ∑' z, ∑' w, μ {ω | z ∈ S ω ∧ w ∈ T ω} =
      ∫⁻ ω, ((S ω).encard : ℝ≥0∞) * (T ω).encard ∂μ := by
  classical
  have h1 (z w : Site) : μ {ω | z ∈ S ω ∧ w ∈ T ω} =
      ∫⁻ ω, (if z ∈ S ω then 1 else 0) * (if w ∈ T ω then 1 else 0) ∂μ := by
    have he : {ω | z ∈ S ω ∧ w ∈ T ω} = {ω | z ∈ S ω} ∩ {ω | w ∈ T ω} := rfl
    rw [he, ← lintegral_indicator_one ((hS z).inter (hT w))]
    congr 1
    funext ω
    by_cases h₁ : z ∈ S ω <;> by_cases h₂ : w ∈ T ω <;> simp [h₁, h₂]
  have hm (z w : Site) : Measurable fun ω =>
      (if z ∈ S ω then (1 : ℝ≥0∞) else 0) * (if w ∈ T ω then 1 else 0) :=
    (Measurable.ite (hS z) measurable_const measurable_const).mul
      (Measurable.ite (hT w) measurable_const measurable_const)
  simp_rw [h1]
  have h2 (z : Site) : ∑' w, ∫⁻ ω, (if z ∈ S ω then (1 : ℝ≥0∞) else 0) *
      (if w ∈ T ω then 1 else 0) ∂μ = ∫⁻ ω, ∑' w, (if z ∈ S ω then (1 : ℝ≥0∞) else 0) *
      (if w ∈ T ω then 1 else 0) ∂μ :=
    (lintegral_tsum fun w => (hm z w).aemeasurable).symm
  simp_rw [h2]
  rw [← lintegral_tsum fun z => (Measurable.tsum fun w => hm z w).aemeasurable]
  congr 1
  funext ω
  have hc (A : Set Site) : ∑' z, (if z ∈ A then (1 : ℝ≥0∞) else 0) = A.encard := by
    rw [← ENNReal.tsum_set_one, tsum_subtype A (fun _ => (1 : ℝ≥0∞))]
    rfl
  simp_rw [ENNReal.tsum_mul_left, hc, ENNReal.tsum_mul_right, hc]

/-- `a b ≤ n a² + b² / n` in `ℝ≥0∞`. -/
theorem mul_le_weighted_squares (a b : ℝ≥0∞) {n : ℝ≥0∞} (hn : n ≠ 0) (hn' : n ≠ ⊤) :
    a * b ≤ n * a ^ 2 + b ^ 2 / n := by
  rcases le_or_gt b (n * a) with h | h
  · calc a * b ≤ a * (n * a) := by gcongr
      _ = n * a ^ 2 := by ring
      _ ≤ _ := le_self_add
  · have ha : a ≤ b / n := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl hn'), mul_comm]
      exact h.le
    calc a * b ≤ b / n * b := by gcongr
      _ = b ^ 2 / n := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ ≤ _ := le_add_self

/-! ### Domination of the exterior-label sums -/

/-- The deleted vertex deficit `D^U(x,x';y,y')` in a thinned configuration `T ω`: the free-box -/
noncomputable def thinDeficit (L : ℕ) (β : ℝ≥0) (T : (Bond → Bool) → Bond → Bool)
    (U : Finset Site) (x x' y y' : Site) : ℝ :=
  (percolationMeasure L β {ω | x' ∈ clusterOff U (T ω) x}).toReal *
      (percolationMeasure L β {ω | y' ∈ clusterOff U (T ω) y}).toReal -
    (percolationMeasure L β {ω | x' ∈ clusterOff U (T ω) x ∧ y' ∈ clusterOff U (T ω) y ∧
      y ∉ clusterOff U (T ω) x}).toReal

theorem thinDeficit_id (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x x' y y' : Site) :
    thinDeficit L β id U x x' y y' = vertexDeficit L β U x x' y y' := by
  simp only [thinDeficit, vertexDeficit, twoPointOff, ENNReal.toReal_mul, id]

/-- A thinned deleted cluster lies in the lattice cluster. -/
theorem clusterOff_thin_subset {T : (Bond → Bool) → Bond → Bool} (hT : ∀ ω, T ω ≤ ω)
    (U : Finset Site) (ω : Bond → Bool) (x : Site) :
    clusterOff U (T ω) x ⊆ cluster ω x := by
  rintro z ⟨_, hz⟩
  exact cluster_mono ((closeAt_le_self' U (T ω)).trans (hT ω)) x hz

/-- **Pointwise domination of the deficit** by the two-point product plus the joint connection
probability (no BK needed). -/
theorem ofReal_abs_thinDeficit_le (L : ℕ) (β : ℝ≥0) {T : (Bond → Bool) → Bond → Bool}
    (hT : ∀ ω, T ω ≤ ω) (U : Finset Site) (x x' y y' : Site) :
    ENNReal.ofReal |thinDeficit L β T U x x' y y'| ≤
      percolationMeasure L β {ω | x' ∈ cluster ω x} *
          percolationMeasure L β {ω | y' ∈ cluster ω y} +
        percolationMeasure L β {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y} := by
  set μ := percolationMeasure L β
  have hA : μ {ω | x' ∈ clusterOff U (T ω) x} ≤ μ {ω | x' ∈ cluster ω x} :=
    measure_mono fun ω h => clusterOff_thin_subset hT U ω x h
  have hB : μ {ω | y' ∈ clusterOff U (T ω) y} ≤ μ {ω | y' ∈ cluster ω y} :=
    measure_mono fun ω h => clusterOff_thin_subset hT U ω y h
  have hC : μ {ω | x' ∈ clusterOff U (T ω) x ∧ y' ∈ clusterOff U (T ω) y ∧
      y ∉ clusterOff U (T ω) x} ≤ μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y} :=
    measure_mono fun ω h =>
      ⟨clusterOff_thin_subset hT U ω x h.1, clusterOff_thin_subset hT U ω y h.2.1⟩
  have h1 : |thinDeficit L β T U x x' y y'| ≤
      (μ {ω | x' ∈ cluster ω x}).toReal * (μ {ω | y' ∈ cluster ω y}).toReal +
        (μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y}).toReal := by
    unfold thinDeficit
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    all_goals exact measure_ne_top _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_mul
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem measurableSet_mem_cluster_root (x z : Site) :
    MeasurableSet {ω : Bond → Bool | z ∈ cluster ω x} :=
  Bridge.measurable_cluster x (measurableSet_mem z)

theorem measurable_encard_cluster (x : Site) :
    Measurable fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

/-- `∑_z P(z ∈ K_x) = χ`. -/
theorem tsum_measure_mem_cluster (L : ℕ) (β : ℝ≥0) (x : Site) :
    ∑' z, percolationMeasure L β {ω | z ∈ cluster ω x} = susceptibility L β := by
  rw [tsum_measure_mem _ (fun ω => cluster ω x) (measurableSet_mem_cluster_root x),
    lintegral_cluster_translate L β x (fun K => (K.encard : ℝ≥0∞))
      (fun K => by rw [(add_left_injective x).encard_image]), susceptibility]

/-- `𝔼|K_x|^k = 𝔼|K_0|^k`. -/
theorem lintegral_encard_pow_translate (L : ℕ) (β : ℝ≥0) (x : Site) (k : ℕ) :
    ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β :=
  lintegral_cluster_translate L β x (fun K => (K.encard : ℝ≥0∞) ^ k)
    (fun K => by rw [(add_left_injective x).encard_image])

/-- `∑_(z,w) P(z ∈ K_x, w ∈ K_y) ≤ 2 𝔼|K_0|²`. -/
theorem tsum_tsum_measure_mem_cluster_le (L : ℕ) (β : ℝ≥0) (x y : Site) :
    ∑' z, ∑' w, percolationMeasure L β {ω | z ∈ cluster ω x ∧ w ∈ cluster ω y} ≤
      2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
  rw [tsum_tsum_measure_mem _ (fun ω => cluster ω x) (fun ω => cluster ω y)
    (measurableSet_mem_cluster_root x) (measurableSet_mem_cluster_root y)]
  calc ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) * (cluster ω y).encard ∂percolationMeasure L β
      ≤ ∫⁻ ω, (((cluster ω x).encard : ℝ≥0∞) ^ 2 + ((cluster ω y).encard : ℝ≥0∞) ^ 2)
          ∂percolationMeasure L β := by
        refine lintegral_mono fun ω => ?_
        have := mul_le_weighted_squares ((cluster ω x).encard : ℝ≥0∞)
          ((cluster ω y).encard : ℝ≥0∞) one_ne_zero ENNReal.one_ne_top
        simpa only [one_mul, div_one] using this
    _ = 2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
        rw [lintegral_add_left ((measurable_encard_cluster x).pow_const 2),
          lintegral_encard_pow_translate L β x, lintegral_encard_pow_translate L β y, two_mul]

/-- **Domination of the exterior-label sums.** For every thinning below the identity (the free-box
window or the lattice), the deficit is absolutely summable in both exterior labels, with the bound
`χ² + 2 𝔼|K_0|²`. -/
theorem tsum_ofReal_abs_thinDeficit_le (L : ℕ) (β : ℝ≥0) {T : (Bond → Bool) → Bond → Bool}
    (hT : ∀ ω, T ω ≤ ω) (U : Finset Site) (x y : Site) :
    ∑' x', ∑' y', ENNReal.ofReal |thinDeficit L β T U x x' y y'| ≤
      susceptibility L β ^ 2 +
        2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
  calc ∑' x', ∑' y', ENNReal.ofReal |thinDeficit L β T U x x' y y'|
      ≤ ∑' x', ∑' y', (percolationMeasure L β {ω | x' ∈ cluster ω x} *
          percolationMeasure L β {ω | y' ∈ cluster ω y} +
        percolationMeasure L β {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y}) :=
        tsum_le_tsum fun x' => tsum_le_tsum fun y' =>
          ofReal_abs_thinDeficit_le L β hT U x x' y y'
    _ = susceptibility L β ^ 2 + ∑' x', ∑' y',
          percolationMeasure L β {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y} := by
        simp_rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          tsum_measure_mem_cluster, sq]
    _ ≤ _ := by gcongr; exact tsum_tsum_measure_mem_cluster_le L β x y

/-! ### Window deficit against lattice deficit -/

theorem toReal_measure_le_add {μ : Measure (Bond → Bool)} [IsProbabilityMeasure μ]
    {s t u : Set (Bond → Bool)} (h : s ⊆ t ∪ u) :
    (μ s).toReal ≤ (μ t).toReal + (μ u).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono h).trans (measure_union_le _ _))

theorem toReal_measure_mono {μ : Measure (Bond → Bool)} [IsProbabilityMeasure μ]
    {s t : Set (Bond → Bool)} (h : s ⊆ t) : (μ s).toReal ≤ (μ t).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

/-- **Window against lattice deficit, one pair of exterior labels.** `Ex`, `Ey` are events outside of
which the lattice clusters of `x` and `y` lie in the window `S` (for instance exits from sup-balls
inside `S`). -/
theorem abs_window_sub_vertexDeficit_le (L : ℕ) (β : ℝ≥0) (S U : Finset Site)
    (x x' y y' : Site) (Ex Ey : Set (Bond → Bool))
    (hEx : ∀ ω ∉ Ex, cluster ω x ⊆ (S : Set Site))
    (hEy : ∀ ω ∉ Ey, cluster ω y ⊆ (S : Set Site)) :
    |(if x' ∈ S ∧ y' ∈ S then thinDeficit L β (Auxiliary818.window S) U x x' y y' else 0) -
        vertexDeficit L β U x x' y y'| ≤
      (percolationMeasure L β {ω | x' ∈ cluster ω x ∧ ω ∈ Ex}).toReal *
          (percolationMeasure L β {ω | y' ∈ cluster ω y}).toReal +
        (percolationMeasure L β {ω | x' ∈ cluster ω x}).toReal *
          (percolationMeasure L β {ω | y' ∈ cluster ω y ∧ ω ∈ Ey}).toReal +
        (percolationMeasure L β {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex}).toReal +
        (percolationMeasure L β {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey}).toReal := by
  set μ := percolationMeasure L β
  set W := Auxiliary818.window S
  have hsub (ω : Bond → Bool) (z : Site) : clusterOff U ω z ⊆ cluster ω z :=
    clusterOff_thin_subset (T := id) (fun _ => le_rfl) U ω z
  have hWx (ω : Bond → Bool) (h : ω ∉ Ex) : clusterOff U (W ω) x = clusterOff U ω x :=
    clusterOff_window_eq S U ω x (hEx ω h)
  have hWy (ω : Bond → Bool) (h : ω ∉ Ey) : clusterOff U (W ω) y = clusterOff U ω y :=
    clusterOff_window_eq S U ω y (hEy ω h)
  rw [← thinDeficit_id]
  unfold thinDeficit
  simp only [id]
  set a := (μ {ω | x' ∈ clusterOff U ω x}).toReal
  set aS := (μ {ω | x' ∈ clusterOff U (W ω) x}).toReal
  set b := (μ {ω | y' ∈ clusterOff U ω y}).toReal
  set bS := (μ {ω | y' ∈ clusterOff U (W ω) y}).toReal
  set c := (μ {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧
    y ∉ clusterOff U ω x}).toReal
  set cS := (μ {ω | x' ∈ clusterOff U (W ω) x ∧ y' ∈ clusterOff U (W ω) y ∧
    y ∉ clusterOff U (W ω) x}).toReal
  set X := (μ {ω | x' ∈ cluster ω x}).toReal
  set Y := (μ {ω | y' ∈ cluster ω y}).toReal
  set Xe := (μ {ω | x' ∈ cluster ω x ∧ ω ∈ Ex}).toReal
  set Ye := (μ {ω | y' ∈ cluster ω y ∧ ω ∈ Ey}).toReal
  set Z1 := (μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex}).toReal
  set Z2 := (μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey}).toReal
  have ha0 : 0 ≤ aS := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ bS := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcS0 : 0 ≤ cS := ENNReal.toReal_nonneg
  have hXe : 0 ≤ Xe := ENNReal.toReal_nonneg
  have hYe : 0 ≤ Ye := ENNReal.toReal_nonneg
  have hZ1 : 0 ≤ Z1 := ENNReal.toReal_nonneg
  have hZ2 : 0 ≤ Z2 := ENNReal.toReal_nonneg
  have haS : aS ≤ a := toReal_measure_mono fun ω h => clusterOff_window_subset S U ω x h
  have hbS : bS ≤ b := toReal_measure_mono fun ω h => clusterOff_window_subset S U ω y h
  have haX : a ≤ X := toReal_measure_mono fun ω h => hsub ω x h
  have hbY : b ≤ Y := toReal_measure_mono fun ω h => hsub ω y h
  have ha1 : a ≤ aS + Xe := toReal_measure_le_add fun ω h => by
    by_cases he : ω ∈ Ex
    · exact Or.inr ⟨hsub ω x h, he⟩
    · left
      change x' ∈ clusterOff U (W ω) x
      rw [hWx ω he]
      exact h
  have hb1 : b ≤ bS + Ye := toReal_measure_le_add fun ω h => by
    by_cases he : ω ∈ Ey
    · exact Or.inr ⟨hsub ω y h, he⟩
    · left
      change y' ∈ clusterOff U (W ω) y
      rw [hWy ω he]
      exact h
  have hc1 : c ≤ cS + (Z1 + Z2) := by
    refine (toReal_measure_le_add (t := {ω | x' ∈ clusterOff U (W ω) x ∧
      y' ∈ clusterOff U (W ω) y ∧ y ∉ clusterOff U (W ω) x})
      (u := {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} ∪
        {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey}) fun ω h => ?_).trans
      (add_le_add le_rfl (toReal_measure_le_add subset_rfl))
    by_cases he : ω ∈ Ex
    · exact Or.inr (Or.inl ⟨hsub ω x h.1, hsub ω y h.2.1, he⟩)
    by_cases he' : ω ∈ Ey
    · exact Or.inr (Or.inr ⟨hsub ω x h.1, hsub ω y h.2.1, he'⟩)
    left
    change x' ∈ clusterOff U (W ω) x ∧ y' ∈ clusterOff U (W ω) y ∧
      y ∉ clusterOff U (W ω) x
    rw [hWx ω he, hWy ω he']
    exact h
  have hc2 : cS ≤ c + (Z1 + Z2) := by
    refine (toReal_measure_le_add (t := {ω | x' ∈ clusterOff U ω x ∧
      y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x})
      (u := {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} ∪
        {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey}) fun ω h => ?_).trans
      (add_le_add le_rfl (toReal_measure_le_add subset_rfl))
    have h1 : x' ∈ cluster ω x :=
      hsub ω x (clusterOff_window_subset S U ω x h.1)
    have h2 : y' ∈ cluster ω y :=
      hsub ω y (clusterOff_window_subset S U ω y h.2.1)
    by_cases he : ω ∈ Ex
    · exact Or.inr (Or.inl ⟨h1, h2, he⟩)
    by_cases he' : ω ∈ Ey
    · exact Or.inr (Or.inr ⟨h1, h2, he'⟩)
    left
    have h' := h
    change x' ∈ clusterOff U (W ω) x ∧ y' ∈ clusterOff U (W ω) y ∧
      y ∉ clusterOff U (W ω) x at h'
    rw [hWx ω he, hWy ω he'] at h'
    exact h'
  split_ifs with hin
  · -- both labels in the window
    have e1 : a * b - aS * bS = (a - aS) * b + aS * (b - bS) := by ring
    have e2 : (a - aS) * b ≤ Xe * Y :=
      mul_le_mul (by linarith) hbY (by linarith) hXe
    have e3 : aS * (b - bS) ≤ X * Ye :=
      mul_le_mul (haS.trans haX) (by linarith) (by linarith) (ha0.trans (haS.trans haX))
    have e4 : 0 ≤ (a - aS) * b := mul_nonneg (by linarith) (hb0.trans hbS)
    have e5 : 0 ≤ aS * (b - bS) := mul_nonneg ha0 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · -- a label outside the window
    have hout : a ≤ Xe ∧ c ≤ Z1 ∨ b ≤ Ye ∧ c ≤ Z2 := by
      rcases not_and_or.mp hin with hx | hy
      · refine Or.inl ⟨toReal_measure_mono fun ω h => ⟨hsub ω x h, ?_⟩,
          toReal_measure_mono fun ω h => ⟨hsub ω x h.1, hsub ω y h.2.1, ?_⟩⟩
        · by_contra he
          exact hx (by exact_mod_cast hEx ω he (hsub ω x h))
        · by_contra he
          exact hx (by exact_mod_cast hEx ω he (hsub ω x h.1))
      · refine Or.inr ⟨toReal_measure_mono fun ω h => ⟨hsub ω y h, ?_⟩,
          toReal_measure_mono fun ω h => ⟨hsub ω x h.1, hsub ω y h.2.1, ?_⟩⟩
        · by_contra he
          exact hy (by exact_mod_cast hEy ω he (hsub ω y h))
        · by_contra he
          exact hy (by exact_mod_cast hEy ω he (hsub ω y h.2.1))
    have hab : 0 ≤ a * b := mul_nonneg (ha0.trans haS) (hb0.trans hbS)
    rw [zero_sub, abs_neg]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hab, abs_of_nonneg hc0]
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : a * b ≤ Xe * Y := mul_le_mul h1 hbY (hb0.trans hbS) hXe
      nlinarith [mul_nonneg (ha0.trans (haS.trans haX)) hYe]
    · have : a * b ≤ X * Ye := mul_le_mul haX h1 (hb0.trans hbS) (ha0.trans (haS.trans haX))
      nlinarith [mul_nonneg hXe (hb0.trans (hbS.trans hbY))]

/-- The summed window-against-lattice gap, in `ℝ≥0∞`, by the weighted bad-event moments. -/
theorem tsum_window_sub_vertexDeficit_le (L : ℕ) (β : ℝ≥0) (S U : Finset Site)
    (x y : Site) (Ex Ey : Set (Bond → Bool)) (hmx : MeasurableSet Ex) (hmy : MeasurableSet Ey)
    (hEx : ∀ ω ∉ Ex, cluster ω x ⊆ (S : Set Site))
    (hEy : ∀ ω ∉ Ey, cluster ω y ⊆ (S : Set Site)) :
    ∑' x', ∑' y', ENNReal.ofReal |(if x' ∈ S ∧ y' ∈ S then
        thinDeficit L β (Auxiliary818.window S) U x x' y y' else 0) - vertexDeficit L β U x x' y y'| ≤
      (∫⁻ ω in Ex, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L β) *
          susceptibility L β +
        susceptibility L β * ∫⁻ ω in Ey, ((cluster ω y).encard : ℝ≥0∞) ∂percolationMeasure L β +
        ∫⁻ ω in Ex, ((cluster ω x).encard : ℝ≥0∞) * (cluster ω y).encard
          ∂percolationMeasure L β +
        ∫⁻ ω in Ey, ((cluster ω y).encard : ℝ≥0∞) * (cluster ω x).encard
          ∂percolationMeasure L β := by
  set μ := percolationMeasure L β
  have hpt (x' y' : Site) := abs_window_sub_vertexDeficit_le L β S U x x' y y' Ex Ey hEx hEy
  have hof (x' y' : Site) : ENNReal.ofReal |(if x' ∈ S ∧ y' ∈ S then
      thinDeficit L β (Auxiliary818.window S) U x x' y y' else 0) - vertexDeficit L β U x x' y y'| ≤
      μ {ω | x' ∈ cluster ω x ∧ ω ∈ Ex} * μ {ω | y' ∈ cluster ω y} +
        μ {ω | x' ∈ cluster ω x} * μ {ω | y' ∈ cluster ω y ∧ ω ∈ Ey} +
        μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} +
        μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey} := by
    refine (ENNReal.ofReal_le_ofReal (hpt x' y')).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  -- the restricted cluster sets
  let Sx (ω : Bond → Bool) : Set Site := {z | z ∈ cluster ω x ∧ ω ∈ Ex}
  let Sy (ω : Bond → Bool) : Set Site := {z | z ∈ cluster ω y ∧ ω ∈ Ey}
  have hSx (z : Site) : MeasurableSet {ω | z ∈ Sx ω} :=
    (measurableSet_mem_cluster_root x z).inter hmx
  have hSy (z : Site) : MeasurableSet {ω | z ∈ Sy ω} :=
    (measurableSet_mem_cluster_root y z).inter hmy
  have hencx (ω : Bond → Bool) : ((Sx ω).encard : ℝ≥0∞) =
      Ex.indicator (fun ω => ((cluster ω x).encard : ℝ≥0∞)) ω := by
    by_cases h : ω ∈ Ex <;> simp [Sx, h]
  have hency (ω : Bond → Bool) : ((Sy ω).encard : ℝ≥0∞) =
      Ey.indicator (fun ω => ((cluster ω y).encard : ℝ≥0∞)) ω := by
    by_cases h : ω ∈ Ey <;> simp [Sy, h]
  have h1 : ∑' x', μ {ω | x' ∈ cluster ω x ∧ ω ∈ Ex} =
      ∫⁻ ω in Ex, ((cluster ω x).encard : ℝ≥0∞) ∂μ := by
    refine (tsum_measure_mem μ Sx hSx).trans ?_
    rw [← lintegral_indicator hmx]
    exact lintegral_congr hencx
  have h2 : ∑' y', μ {ω | y' ∈ cluster ω y ∧ ω ∈ Ey} =
      ∫⁻ ω in Ey, ((cluster ω y).encard : ℝ≥0∞) ∂μ := by
    refine (tsum_measure_mem μ Sy hSy).trans ?_
    rw [← lintegral_indicator hmy]
    exact lintegral_congr hency
  have h3 : ∑' x', ∑' y', μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} =
      ∫⁻ ω in Ex, ((cluster ω x).encard : ℝ≥0∞) * (cluster ω y).encard ∂μ := by
    have hset (x' y' : Site) : {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} =
        {ω | x' ∈ Sx ω ∧ y' ∈ cluster ω y} := by
      ext ω
      simp only [Sx, Set.mem_ofPred_eq]
      tauto
    simp_rw [hset]
    rw [tsum_tsum_measure_mem μ Sx (fun ω => cluster ω y) hSx
      (measurableSet_mem_cluster_root y), ← lintegral_indicator hmx]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ Ex <;> simp [Sx, h]
  have h4 : ∑' x', ∑' y', μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey} =
      ∫⁻ ω in Ey, ((cluster ω y).encard : ℝ≥0∞) * (cluster ω x).encard ∂μ := by
    have hset (x' y' : Site) : {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey} =
        {ω | x' ∈ cluster ω x ∧ y' ∈ Sy ω} := by
      ext ω
      simp only [Sy, Set.mem_ofPred_eq]
    simp_rw [hset]
    rw [tsum_tsum_measure_mem μ (fun ω => cluster ω x) Sy
      (measurableSet_mem_cluster_root x) hSy, ← lintegral_indicator hmy]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ Ey <;> simp [Sy, h, mul_comm]
  calc _ ≤ ∑' x', ∑' y', (μ {ω | x' ∈ cluster ω x ∧ ω ∈ Ex} * μ {ω | y' ∈ cluster ω y} +
        μ {ω | x' ∈ cluster ω x} * μ {ω | y' ∈ cluster ω y ∧ ω ∈ Ey} +
        μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ex} +
        μ {ω | x' ∈ cluster ω x ∧ y' ∈ cluster ω y ∧ ω ∈ Ey}) :=
        tsum_le_tsum fun x' => tsum_le_tsum fun y' => hof x' y'
    _ = _ := by
        have hχx : ∑' z, μ {ω | z ∈ cluster ω x} = susceptibility L β :=
          tsum_measure_mem_cluster L β x
        have hχy : ∑' z, μ {ω | z ∈ cluster ω y} = susceptibility L β :=
          tsum_measure_mem_cluster L β y
        simp_rw [tsum_add]
        rw [h3, h4]
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [h1, h2, hχx, hχy]

theorem measurableSet_exitSet (x : Site) (R : ℕ) : MeasurableSet (exitSet x R) := by
  have hK : {K : Set Site | ∃ y ∈ K, ∃ i, (R : ℤ) < |y i - x i|} =
      ⋃ y : Site, ⋃ (_ : ∃ i, (R : ℤ) < |y i - x i|), {K | y ∈ K} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, h, hy⟩, fun ⟨y, h, hy⟩ => ⟨y, hy, h⟩⟩
  have hm : MeasurableSet {K : Set Site | ∃ y ∈ K, ∃ i, (R : ℤ) < |y i - x i|} := by
    rw [hK]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => measurableSet_mem y
  exact (Bridge.measurable_cluster x) hm

/-- **Uniform window gap.** Below `β_c`, the summed gap between the window deficit and the lattice
deficit is uniformly small on `[0, β₂]` for all large windows. -/
theorem uniform_window_gap {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x y : Site) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ β ≤ β₂,
      ∑' x', ∑' y', ENNReal.ofReal |(if x' ∈ S ∧ y' ∈ S then
        thinDeficit L β (Auxiliary818.window S) U x x' y y' else 0) - vertexDeficit L β U x x' y y'| ≤
        6 * ε := by
  set χ₂ := susceptibility L β₂
  set M₂ := ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β₂
  have hχ₂ : χ₂ ≠ ⊤ := by
    have := lintegral_encard_pow_lt_top hβ₂ 1
    simp only [pow_one] at this
    exact this.ne
  have hM₂ : M₂ ≠ ⊤ := (lintegral_encard_pow_lt_top hβ₂ 2).ne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ε / M₂)
    (ENNReal.div_pos_iff.mpr ⟨hε.ne', hM₂⟩).ne'
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h
    rw [h, ENNReal.inv_zero] at hn
    exact not_top_lt hn
  have hMn : M₂ / n ≤ ε := by
    rw [ENNReal.div_eq_inv_mul, mul_comm]
    exact (mul_le_mul' (le_refl M₂) hn.le).trans ENNReal.mul_div_le
  obtain ⟨R₁, hR₁⟩ := uniform_exit hβ₂ 1 (ε := ε / χ₂)
    (ENNReal.div_pos_iff.mpr ⟨hε.ne', hχ₂⟩)
  obtain ⟨R₂, hR₂⟩ := uniform_exit hβ₂ 2 (ε := ε / n)
    (ENNReal.div_pos_iff.mpr ⟨hε.ne', ENNReal.natCast_ne_top n⟩)
  set R := max R₁ R₂
  filter_upwards [eventually_ge_atTop (supBall x R ∪ supBall y R)] with S hS β hβ
  have hEx (ω : Bond → Bool) (h : ω ∉ exitSet x R) : cluster ω x ⊆ (S : Set Site) :=
    (cluster_subset_supBall h).trans (by exact_mod_cast Finset.union_subset_left hS)
  have hEy (ω : Bond → Bool) (h : ω ∉ exitSet y R) : cluster ω y ⊆ (S : Set Site) :=
    (cluster_subset_supBall h).trans (by exact_mod_cast Finset.union_subset_right hS)
  refine (tsum_window_sub_vertexDeficit_le L β S U x y _ _ (measurableSet_exitSet x R)
    (measurableSet_exitSet y R) hEx hEy).trans ?_
  have hχ : susceptibility L β ≤ χ₂ := susceptibility_mono L hβ
  have hM (z : Site) : ∫⁻ ω, ((cluster ω z).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β ≤ M₂ := by
    rw [lintegral_encard_pow_translate]
    exact lintegral_cluster_mono L hβ (Bridge.measurable_coe_encard.pow_const 2)
      fun K K' h => pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (Set.encard_le_encard h)) 2
  have h1 (z : Site) : (∫⁻ ω in exitSet z R, ((cluster ω z).encard : ℝ≥0∞)
      ∂percolationMeasure L β) * susceptibility L β ≤ ε := by
    have := hR₁ R (le_max_left _ _) β hβ z
    simp only [pow_one] at this
    calc _ ≤ ε / χ₂ * χ₂ := mul_le_mul' this hχ
      _ ≤ ε := by rw [mul_comm]; exact ENNReal.mul_div_le
  have h3 (z w : Site) : ∫⁻ ω in exitSet z R, ((cluster ω z).encard : ℝ≥0∞) * (cluster ω w).encard
      ∂percolationMeasure L β ≤ 2 * ε := by
    calc _ ≤ ∫⁻ ω in exitSet z R, ((n : ℝ≥0∞) * ((cluster ω z).encard : ℝ≥0∞) ^ 2 +
          (n : ℝ≥0∞)⁻¹ * ((cluster ω w).encard : ℝ≥0∞) ^ 2) ∂percolationMeasure L β := by
          refine lintegral_mono fun ω => ?_
          have := mul_le_weighted_squares ((cluster ω z).encard : ℝ≥0∞)
            ((cluster ω w).encard : ℝ≥0∞) hn0 (ENNReal.natCast_ne_top n)
          rwa [ENNReal.div_eq_inv_mul] at this
      _ = (n : ℝ≥0∞) * ∫⁻ ω in exitSet z R, ((cluster ω z).encard : ℝ≥0∞) ^ 2
            ∂percolationMeasure L β + (n : ℝ≥0∞)⁻¹ * ∫⁻ ω in exitSet z R,
              ((cluster ω w).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
          rw [lintegral_add_left (((measurable_encard_cluster z).pow_const 2).const_mul _),
            lintegral_const_mul _ ((measurable_encard_cluster z).pow_const 2),
            lintegral_const_mul _ ((measurable_encard_cluster w).pow_const 2)]
      _ ≤ (n : ℝ≥0∞) * (ε / n) + (n : ℝ≥0∞)⁻¹ * M₂ := by
          gcongr
          · exact hR₂ R (le_max_right _ _) β hβ z
          · exact setLIntegral_le_lintegral _ _ |>.trans (hM w)
      _ ≤ 2 * ε := by
          rw [two_mul, ← ENNReal.div_eq_inv_mul]
          exact add_le_add ENNReal.mul_div_le hMn
  calc _ ≤ ε + ε + 2 * ε + 2 * ε := by
        gcongr
        · exact h1 x
        · rw [mul_comm]; exact h1 y
        · exact h3 x y
        · exact h3 y x
    _ = 6 * ε := by ring

end Auxiliary2343
end Z6
