module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Switching.Exterior
public import Z6.TwoPoint.Library
public import Z6.Proofs.ClockPairBridgeRemainderGLawReroot
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux3

/-!
# Contacts with a small origin side at a prescribed displacement
Source: `tp:small`, steps 2 to 4, at a fixed subcritical intensity.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

/-- The test that the cluster of the origin has at most `R` sites. -/
@[expose] noncomputable def smallTest (R : ℝ) (σ : Config) (_u _v : Pt) : ℝ≥0∞ :=
  if ((cluster σ 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0

/-- The test for the event `mid`: a small cluster with many separating bonds. -/
@[expose] noncomputable def farTest (k : ℕ) (R : ℝ) (σ : Config) (u _v : Pt) : ℝ≥0∞ :=
  if σ ∈ mid u k R then 1 else 0

/-- Contact weight of `K` and `K_x` when the first cluster is small. -/
@[expose] noncomputable def side (L : ℕ) (β : ℝ≥0) (R : ℝ) (x : Pt) : ℝ≥0∞ :=
  ∫⁻ ω, closedTest L x (smallTest R) ω ∂percolationMeasure L β

/-- `χ⁻¹ P(u ∈ K, |K| ≤ R, k ≤ 2N(0,u))`. -/
@[expose] noncomputable def piece (L : ℕ) (β : ℝ≥0) (k : ℕ) (R : ℝ) (u : Pt) : ℝ :=
  (percolationMeasure L β (mid u k R)).toReal / chiReal L β

theorem measurableSet_encard_le (R : ℝ) :
    MeasurableSet {ω : Config | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R} :=
  measurableSet_le measurable_encard_cluster measurable_const

theorem measurable_small (R : ℝ) (u v : Pt) : Measurable fun ω => smallTest R ω u v :=
  Measurable.ite (measurableSet_encard_le R) measurable_const measurable_const

theorem measurable_far (k : ℕ) (R : ℝ) (u v : Pt) : Measurable fun ω => farTest k R ω u v :=
  Measurable.ite (measurableSet_mid u k R) measurable_const measurable_const

theorem measurable_few (k : ℕ) (R : ℝ) (u v : Pt) : Measurable fun ω => fewTest k R ω u v :=
  Measurable.ite ((measurableSet_encard_le R).inter (measurableSet_mid u k R).compl)
    measurable_const measurable_const

theorem small_split (L : ℕ) (x : Pt) (k : ℕ) (R : ℝ) (ω : Config) :
    closedTest L x (smallTest R) ω ≤
      closedTest L x (fewTest k R) ω + closedTest L x (farTest k R) ω := by
  simp only [closedTest_eq]
  rw [← tsum_add]
  refine tsum_le_tsum fun u => ?_
  dsimp only
  rw [← tsum_add]
  refine tsum_le_tsum fun v => ?_
  dsimp only
  rw [← mul_add]
  gcongr
  unfold closedTerm smallTest fewTest farTest
  by_cases h : x ∉ cluster ω 0 ∧ u ∈ cluster ω 0 ∧ v ∈ cluster ω x
  · simp only [ite_eq_left h]
    by_cases h1 : ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R <;>
      by_cases h2 : ω ∈ mid u k R <;> simp [h1, h2]
  · simp only [ite_eq_right h]; simp

theorem few_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) (x : Pt)
    {k : ℝ} (hk : 2 ≤ k) (R : ℝ) :
    ∫⁻ ω, closedTest L x (fewTest ⌈k⌉₊ R) ω ∂percolationMeasure L β ≤
      ENNReal.ofReal (aBond L β * k * tau L β x) := by
  rw [← switch_mul hL hb hs x _ (measurable_few _ R)]
  have h : ∫⁻ ω, openTest x (fewTest ⌈k⌉₊ R) ω ∂percolationMeasure L β ≤
      ENNReal.ofReal k * twoPoint L β x := by
    refine (lintegral_mono_ae ((ae_all_clusters_finite hs).mono fun ω h =>
      few_count x hk R (h 0))).trans ?_
    rw [lintegral_indicator_const (measurableSet_connected 0 x)]
    rfl
  have ha := (aBond_pos hL hb).le
  rw [ENNReal.ofReal_mul (mul_nonneg ha (by linarith)), ENNReal.ofReal_mul ha, tau,
    ENNReal.ofReal_toReal (twoPoint_ne_top L β x), mul_assoc]
  gcongr

theorem piece_nonneg {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (u : Pt) :
    0 ≤ piece L β k R u := div_nonneg ENNReal.toReal_nonneg (chi_pos hs).le

theorem piece_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (u : Pt) :
    piece L β k R u ≤ normalizedTwoPoint L β u := by
  refine div_le_div_of_nonneg_right ?_ (chi_pos hs).le
  exact ENNReal.toReal_mono (twoPoint_ne_top L β u)
    (measure_mono fun ω h => (mem_mid.1 h).1)

theorem summable_piece {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) :
    Summable (piece L β k R) :=
  Summable.of_nonneg_of_le (piece_nonneg hs k R) (piece_le hs k R) (summable_normalizedTwoPoint hs)

theorem piece_neg (L : ℕ) (β : ℝ≥0) (k : ℕ) (R : ℝ) (u : Pt) :
    piece L β k R (-u) = piece L β k R u := by
  unfold piece
  congr 2
  rw [← (measurePreserving_shiftConfig L β (-u)).measure_preimage
    (measurableSet_mid (-u) k R).nullMeasurableSet]
  congr 1
  ext ω
  rw [Set.mem_preimage, mem_mid, mem_mid]
  have h0 : cluster (shiftConfig (-u) ω) 0 = (· + -u) '' cluster ω u := by
    rw [← cluster_shiftConfig, add_neg_cancel]
  have h1 : -u ∈ cluster (shiftConfig (-u) ω) 0 ↔ u ∈ cluster ω 0 := by
    have h := add_mem_cluster_shiftConfig_iff (-u) ω u 0
    rw [add_neg_cancel, zero_add] at h
    rw [h, mem_cluster_comm]
  have h2 : pivotalDist (shiftConfig (-u) ω) 0 (-u) = pivotalDist ω 0 u := by
    have h := Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_pivotalDist_shift
      (-u) u 0 ω
    rw [add_neg_cancel, zero_add] at h
    rw [h, Auxiliary583.pivotalDist_comm]
  rw [h1, h2]
  refine and_congr_right fun hu => ?_
  rw [h0, (add_left_injective (-u)).encard_image, cluster_eq_of_mem hu]

/-- The convolution `p * J * μ`. -/
@[expose] noncomputable def tri (L : ℕ) (β : ℝ≥0) (k : ℕ) (R : ℝ) (x : Pt) : ℝ :=
  latticeConv (interaction L) (latticeConv (piece L β k R) (normalizedTwoPoint L β)) x

theorem summable_inner {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (y : Pt) :
    Summable fun u => piece L β k R u * normalizedTwoPoint L β (y - u) :=
  Summable.of_nonneg_of_le
    (fun u => mul_nonneg (piece_nonneg hs k R u) (normalizedTwoPoint_nonneg L β _))
    (fun u => mul_le_of_le_one_right (piece_nonneg hs k R u) (mu_le_one hs _))
    (summable_piece hs k R)

theorem inner_nonneg {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (y : Pt) :
    0 ≤ latticeConv (piece L β k R) (normalizedTwoPoint L β) y :=
  tsum_nonneg fun u => mul_nonneg (piece_nonneg hs k R u) (normalizedTwoPoint_nonneg L β _)

theorem summable_outer {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (x : Pt) :
    Summable fun w => interaction L w *
      latticeConv (piece L β k R) (normalizedTwoPoint L β) (x - w) := by
  refine Summable.of_nonneg_of_le
    (fun w => mul_nonneg (Bridge.interaction_nonneg L w) (inner_nonneg hs k R _)) (fun w => ?_)
    ((Bridge.summable_interaction L).mul_right (∑' u, piece L β k R u))
  refine mul_le_mul_of_nonneg_left ?_ (Bridge.interaction_nonneg L w)
  exact Summable.tsum_le_tsum
    (fun u => mul_le_of_le_one_right (piece_nonneg hs k R u) (mu_le_one hs _))
    (summable_inner hs k R _) (summable_piece hs k R)

theorem tri_nonneg {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (x : Pt) :
    0 ≤ tri L β k R x :=
  tsum_nonneg fun w => mul_nonneg (Bridge.interaction_nonneg L w) (inner_nonneg hs k R _)

theorem ofReal_tri {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) (x : Pt) :
    ENNReal.ofReal (tri L β k R x) = ∑' w : Pt, ∑' u : Pt, ENNReal.ofReal (interaction L w) *
      (ENNReal.ofReal (piece L β k R u) * ENNReal.ofReal (normalizedTwoPoint L β (x - w - u))) := by
  unfold tri
  rw [latticeConv, ENNReal.ofReal_tsum_of_nonneg
    (fun w => mul_nonneg (Bridge.interaction_nonneg L w) (inner_nonneg hs k R _))
    (summable_outer hs k R x)]
  refine tsum_congr fun w => ?_
  rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L w), ENNReal.tsum_mul_left, latticeConv,
    ENNReal.ofReal_tsum_of_nonneg
      (fun u => mul_nonneg (piece_nonneg hs k R u) (normalizedTwoPoint_nonneg L β _))
      (summable_inner hs k R _)]
  congr 1
  exact tsum_congr fun u => ENNReal.ofReal_mul (piece_nonneg hs k R u)

/-- Source: `tp:small`, step 3. -/
theorem far_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (k : ℕ) (R : ℝ) :
    ∫⁻ ω, closedTest L x (farTest k R) ω ∂percolationMeasure L β ≤
      ENNReal.ofReal (chiReal L β ^ 2 * tri L β k R x) := by
  have hc := chi_pos hs
  have hP : ∀ u, percolationMeasure L β (mid u k R) =
      ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (piece L β k R u) := fun u => by
    rw [← ENNReal.ofReal_mul hc.le, piece, mul_div_cancel₀ _ hc.ne',
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hT : ∀ y, twoPoint L β y =
      ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (normalizedTwoPoint L β y) := fun y => by
    rw [← ENNReal.ofReal_mul hc.le, normalizedTwoPoint, mul_div_cancel₀ _ hc.ne',
      ENNReal.ofReal_toReal (twoPoint_ne_top L β y)]
  have hterm : ∀ u v, ∫⁻ ω, closedTerm x (farTest k R) u v ω ∂percolationMeasure L β ≤
      percolationMeasure L β (mid u k R) * twoPoint L β (x - v) := by
    intro u v
    refine le_trans ?_ (exterior_le L β u x v k R)
    have hE : MeasurableSet {ω | ω ∈ mid u k R ∧ x ∉ cluster ω 0 ∧ v ∈ cluster ω x} :=
      (measurableSet_mid u k R).inter
        ((measurableSet_connected 0 x).compl.inter (measurableSet_connected x v))
    rw [← lintegral_indicator_one hE]
    refine lintegral_mono fun ω => ?_
    unfold closedTerm farTest
    by_cases h : x ∉ cluster ω 0 ∧ u ∈ cluster ω 0 ∧ v ∈ cluster ω x
    · rw [ite_eq_left h]
      by_cases h2 : ω ∈ mid u k R
      · rw [ite_eq_left h2, Set.indicator_of_mem (by exact ⟨h2, h.1, h.2.2⟩)]; rfl
      · rw [ite_eq_right h2]; exact zero_le
    · rw [ite_eq_right h]; exact zero_le
  rw [lintegral_closedTest L β x _ (measurable_far k R), ENNReal.ofReal_mul (sq_nonneg _),
    ofReal_tri hs, ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' u : Pt, ∑' v : Pt, ENNReal.ofReal (interaction L (v - u)) *
        (percolationMeasure L β (mid u k R) * twoPoint L β (x - v)) := by
        gcongr with u v
        exact hterm u v
    _ = ∑' u : Pt, ∑' w : Pt, ENNReal.ofReal (interaction L w) *
        (percolationMeasure L β (mid u k R) * twoPoint L β (x - w - u)) := by
        refine tsum_congr fun u => ?_
        rw [← (Equiv.addRight u).tsum_eq]
        refine tsum_congr fun w => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [show x - (w + u) = x - w - u by abel]
    _ = ∑' w : Pt, ∑' u : Pt, ENNReal.ofReal (interaction L w) *
        (percolationMeasure L β (mid u k R) * twoPoint L β (x - w - u)) := tsum_comm
    _ = _ := by
        refine tsum_congr fun w => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun u => ?_
        rw [hP, hT, ENNReal.ofReal_pow hc.le]
        ring

theorem side_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) (x : Pt)
    {k : ℝ} (hk : 2 ≤ k) (R : ℝ) :
    side L β R x ≤
      ENNReal.ofReal (aBond L β * k * tau L β x + chiReal L β ^ 2 * tri L β ⌈k⌉₊ R x) := by
  have h1 : 0 ≤ aBond L β * k * tau L β x :=
    mul_nonneg (mul_nonneg (aBond_pos hL hb).le (by linarith)) ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add h1 (mul_nonneg (sq_nonneg _) (tri_nonneg hs _ R x))]
  refine le_trans (lintegral_mono fun ω => small_split L x ⌈k⌉₊ R ω) ?_
  rw [lintegral_add_left (measurable_closedTest L x _ (measurable_few _ R))]
  exact add_le_add (few_le hL hb hs x hk R) (far_le hs x _ R)

theorem latticeConv_neg {f g : Pt → ℝ} (hf : ∀ u, f (-u) = f u) (hg : ∀ u, g (-u) = g u) (x : Pt) :
    latticeConv f g (-x) = latticeConv f g x := by
  unfold latticeConv
  rw [← (Equiv.neg Pt).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Equiv.neg_apply]
  rw [hf, ← hg, show -(-x - -u) = x - u by abel]

theorem tri_neg (L : ℕ) (β : ℝ≥0) (k : ℕ) (R : ℝ) (x : Pt) :
    tri L β k R (-x) = tri L β k R x :=
  latticeConv_neg (Bridge.interaction_neg L)
    (latticeConv_neg (piece_neg L β k R) (normalizedTwoPoint_neg L β)) x

theorem small_eq (L : ℕ) (R : ℝ) (x : Pt) (ω : Config) :
    closedTest L x (smallTest R) ω = if cluster ω 0 = cluster ω x then 0 else
      mergeRate L (cluster ω 0) (cluster ω x) *
        (if ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0) := by
  unfold closedTest mergeRate smallTest
  simp only [ENNReal.tsum_mul_right]

/-- Source: `tp:small`, step 4: summation over the displacement. -/
theorem side_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hs : Subcritical L β) (R : ℝ) :
    ∑' x, side L β R x = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
        (if (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0)) := by
  set f : Set Pt → ℝ≥0∞ := fun K => if (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0
  have h := (moment_generator hL hs).2.2.1 f
  rw [← h, ← Auxiliary45.lintegral_pair_row_eq_rootBracket hs (fun A _ => f A)]
  unfold side
  rw [← lintegral_tsum fun x =>
    (measurable_closedTest L x _ (measurable_small R)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h2 := Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * f (cluster ω 0))
  simp only [← mul_assoc] at h2
  rw [← h2]
  refine tsum_congr fun x => ?_
  rw [small_eq]
  exact if_congr eq_comm rfl rfl

/-- The same weight seen from the target. -/
theorem closedTest_neg (L : ℕ) (R : ℝ) (x : Pt) (ω : Config) :
    closedTest L (-x) (smallTest R) (shiftConfig (-x) ω) =
      if cluster ω 0 = cluster ω x then 0 else mergeRate L (cluster ω 0) (cluster ω x) *
        (if ((cluster ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0) := by
  rw [small_eq]
  have h0 : cluster (shiftConfig (-x) ω) 0 = (· + -x) '' cluster ω x := by
    rw [← cluster_shiftConfig, add_neg_cancel]
  have h1 : cluster (shiftConfig (-x) ω) (-x) = (· + -x) '' cluster ω 0 := by
    rw [← cluster_shiftConfig, zero_add]
  rw [h0, h1, mergeRate_shift, mergeRate_symm,
    (add_left_injective (-x)).encard_image]
  exact if_congr ((add_left_injective (-x)).image_injective.eq_iff.trans eq_comm) rfl rfl

theorem side_neg (L : ℕ) (β : ℝ≥0) (R : ℝ) (x : Pt) :
    side L β R (-x) = ∫⁻ ω, closedTest L (-x) (smallTest R) (shiftConfig (-x) ω)
      ∂percolationMeasure L β :=
  ((measurePreserving_shiftConfig L β (-x)).lintegral_comp_emb
    (shiftConfig (-x)).measurableEmbedding _).symm

end Z6.TwoPoint.Switching
end
