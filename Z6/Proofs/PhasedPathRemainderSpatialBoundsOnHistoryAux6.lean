module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux3
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux4
import all Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PathChordAndDomainSpatialMomentBounds
import all Z6.Proofs.PathChordAndDomainSpatialMomentBoundsAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.AdditiveWeightedExteriorDomainChange
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux9
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.PathSwitchingCollapseIdentity
import Z6.Assembly.SwitchingLemma
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5

/-!
# Pointwise displacement moments for a coarse history

The endpoint kernel is collapsed by pivotal switching. The two-contact estimates use the
normalized second rate moment followed by the four separate pivotal-distance and displacement
moments.
-/

public section

open Classical MeasureTheory Set Filter UnitAddTorus
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
noncomputable section

private abbrev Site := Fin 6 → ℤ
private abbrev Ω := Bond → Bool

private theorem aux36_weight_add {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (x y : Site) :
    aux36_weight m ξ (x + y) ≤ aux36_weight m ξ x * aux36_weight m ξ y := by
  have hx := div_nonneg (norm_nonneg (latticeEuclid x)) hξ.le
  have hy := div_nonneg (norm_nonneg (latticeEuclid y)) hξ.le
  unfold aux36_weight
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  rw [Auxiliary523.latticeEuclid_add]
  have hm := div_le_div_of_nonneg_right (norm_add_le (latticeEuclid x) (latticeEuclid y)) hξ.le
  rw [add_div] at hm
  nlinarith [mul_nonneg hx hy]

private theorem aux36_weight_neg {m : ℕ} {ξ : ℝ} (z : Site) :
    aux36_weight m ξ (-z) = aux36_weight m ξ z := by
  have h : latticeEuclid (-z) = -latticeEuclid z := by ext i; exact Int.cast_neg _
  simp only [aux36_weight, h, norm_neg]

private theorem aux36_weight_bond {L m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (h : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ ξ) (z : Site) (hz : 0 < interaction L z) :
    aux36_weight m ξ z ≤ ENNReal.ofReal ((2 : ℝ) ^ m) := by
  have hs : ‖latticeEuclid z‖ / ξ ≤ 1 := (div_le_iff₀ hξ).2 (by simpa using h z hz)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) _)

private theorem aux36_weight_le {m p : ℕ} (hmp : m ≤ p) {ξ : ℝ} (hξ : 0 < ξ) (z : Site) :
    aux36_weight m ξ z ≤ ENNReal.ofReal ((2 : ℝ) ^ m) * W ξ p z := by
  unfold aux36_weight W
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 1 ≤ max 1 (‖latticeEuclid z‖ / ξ) := le_max_left _ _
  calc
    _ ≤ (2 * max 1 (‖latticeEuclid z‖ / ξ)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [two_mul]
      exact add_le_add h1 (le_max_right _ _)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hmp) (by positivity)

private theorem aux36_weight_mass {L m p : ℕ} {β : ℝ≥0} {C : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hp : m ≤ p) (hC : 0 ≤ C)
    (h : twoPointMoment L β p + sigmaMoment L β p ≤ C * corrLength L β ^ p) :
    (∑' z, twoPoint L β z * aux36_weight m (corrLength L β) z) ≤
      ENNReal.ofReal (2 ^ m * (1 + C) * chiReal L β) := by
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hρ := normalizedTwoPoint_nonneg L β
  have hs : Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) := by
    have ht := ENNReal.summable_toReal (Auxiliary103.twoPoint_weighted hL hb p).ne
    simpa only [Auxiliary103.radial, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), ENNReal.toReal_ofReal (hρ _)] using ht
  have hmass : (∑' z, ENNReal.ofReal (normalizedTwoPoint L β z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hρ (summable_normalizedTwoPoint hb),
      tsum_normalizedTwoPoint hb, ENNReal.ofReal_one]
  have hW := W_bound (m := p) hξ hC le_rfl hρ hmass hs
    ((le_add_of_nonneg_right (Auxiliary383.sigmaMoment_nonneg' hb p)).trans h)
  have hτ (z : Site) : twoPoint L β z = ENNReal.ofReal (chiReal L β) *
      ENNReal.ofReal (normalizedTwoPoint L β z) := by
    rw [normalizedTwoPoint, ENNReal.ofReal_div_of_pos hχ,
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hχ).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
  calc
    _ ≤ ∑' z, (ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (2 ^ m)) *
        (ENNReal.ofReal (normalizedTwoPoint L β z) * W (corrLength L β) p z) := by
      refine tsum_le_tsum fun z => ?_
      rw [hτ]
      exact (mul_le_mul_right (aux36_weight_le hp hξ z) _).trans_eq (by ac_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hW _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private theorem aux36_weight_pow (m p : ℕ) (ξ : ℝ) (hξ : 0 ≤ ξ) (z : Site) :
    aux36_weight m ξ z ^ p = aux36_weight (m * p) ξ z := by
  rw [aux36_weight, aux36_weight, ← ENNReal.ofReal_pow (by positivity), pow_mul]

private theorem aux36_deficit_budget {L m : ℕ} {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (F : Finset Site) (u v : Site) {S : ℝ≥0∞}
    (hS : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ S) :
    aux36_deficit_cost L β m ξ F u v ≤ S ^ 2 * aux36_weight m ξ (v - u) := by
  let W := aux36_weight m ξ
  let T := fun z => twoPoint L β z * W z
  have hp (z y : Site) : ENNReal.ofReal (vertexDeficit L β F u z v y) ≤
      twoPoint L β (z - u) * twoPoint L β (y - v) := by
    unfold vertexDeficit
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (Auxiliary730.twoPointOff_ne_top L β F u z) (Auxiliary730.twoPointOff_ne_top L β F v y))]
    exact mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β F u z)
      (Auxiliary227.twoPointOff_le_twoPoint L β F v y)
  calc
    _ ≤ ∑' (z : Site) (y : Site), W (v - u) * (T (z - u) * T (y - v)) := by
      refine tsum_le_tsum fun z => tsum_le_tsum fun y => ?_
      have h₁ : W (y - z) ≤ W (v - u) * (W (z - u) * W (y - v)) := by
        have he : y - z = (v - u) + ((-(z - u)) + (y - v)) := by abel
        rw [he]
        exact (aux36_weight_add hξ _ _).trans (mul_le_mul' le_rfl
          ((aux36_weight_add hξ (-(z - u)) (y - v)).trans_eq (by rw [aux36_weight_neg])))
      exact (mul_le_mul' (hp z y) h₁).trans_eq (by unfold T; ac_rfl)
    _ = W (v - u) * ((∑' z, T z) * ∑' z, T z) := by
      simp_rw [← mul_assoc, ENNReal.tsum_mul_left (f := fun y : Site => T (y - v)),
        Auxiliary581.tsum_sub_right T v, ENNReal.tsum_mul_right (f := fun z : Site => W (v - u) * T (z - u)),
        ENNReal.tsum_mul_left (f := fun z : Site => T (z - u)), Auxiliary581.tsum_sub_right T u]
    _ ≤ _ := (mul_le_mul' le_rfl (mul_le_mul' hS hS)).trans_eq (by ring)

private theorem aux36_deletion_bound {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) : Auxiliary582.DeletionBound L β F b c := by
  intro z y
  have h := additive_weighted_exterior_domain_change_of_inputs
    (Exposure.aux36_exterior_domain_change_at_exposed_vertex
      (fun L β A x _ hE => cluster_conditioning_indep L β A x hE))
    exterior_deficits_nonneg_and_domain_order L β hb F (Auxiliary1300.J L b) (Auxiliary1300.J L c) (Auxiliary1300.JF L F)
  exact (h.2 z y).2.1

private theorem aux36_single_mark {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) {C : ℝ}
    (f : Ω → Site → Site → ℝ≥0∞) (hf : ∀ x y, Measurable fun ω => f ω x y)
    (hfClose : ∀ (ω : Ω) (A : Finset Site), cluster ω 0 = (A : Set Site) →
      ∀ x ∉ A, ∀ y ∈ clusterOff A ω x, f (closeAt A ω) x y = f ω x y)
    (hc : ∀ (A : Finset Site) (x : Site), x ∉ A →
      ∫⁻ ω, ∑' v : clusterOff A ω x, f (closeAt A ω) x v ∂percolationMeasure L β ≤
        susceptibility L β * ENNReal.ofReal C) :
    Auxiliary367.rows L β (fun ω A F => Auxiliary367.oneRow L A F (f ω)) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal (C / flowG L β) := by
  let H (x : Site) (η : Ω) := ∑' v : cluster η x, f η x v
  let g (A : Finset Site) (η : Ω) := ∑' x : {x : Site // x ∉ A},
    ENNReal.ofReal (attachWeight L A x) * H x η
  have hm (x : Site) : Measurable (H x) := by
    simp only [H, tsum_subtype (cluster _ x) (f _ x)]
    exact Measurable.tsum fun v => (hf x v).indicator
      (Bridge.measurable_cluster x (measurableSet_mem v))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have he : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  let b := susceptibility L β * ENNReal.ofReal C
  unfold Auxiliary367.rows rootBracket
  refine (ENNReal.div_le_div_right (b := susceptibility L β * b) ?_ _).trans ?_
  swap
  · unfold b
    rw [he, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  have ht : b ≠ ⊤ := ENNReal.mul_ne_top (susceptibility_lt_top hb).ne ENNReal.ofReal_ne_top
  change _ ≤ (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) * b
  rw [← lintegral_mul_const' _ _ ht, lintegral_comp_cluster_eq_tsum hb (fun A => (A.encard : ℝ≥0∞)*b)]
  refine (Auxiliary530.lintegral_root_decomp hb (fun A _ hE => cluster_conditioning_indep L β A 0 hE)
    g (fun A => Measurable.tsum fun x => measurable_const.mul (hm x)) _ ?_).trans_le ?_
  · intro ω A hA
    rw [hA]
    have hn : (A.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (show A.Nonempty from ⟨0, show 0 ∈ (A : Set Site) from hA ▸ mem_cluster_self ω 0⟩))
    simp only [Auxiliary367.oneRow,Auxiliary367.size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
      ENNReal.tsum_mul_left, Auxiliary415.mul_div_cancel_left_ennreal _ hn (ENNReal.natCast_ne_top _)]
    let a (B : Set Site) (x : Site) := ∑' v : B, f ω x v
    let u (B : Set Site) := ∑' y : (A : Set Site), ∑' x : B, Auxiliary367.J L y x * a B x
    refine (tsum_congr_set_coe u (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA).symm).trans ?_
    refine (tsum_congr (fun B : clustersOff A ω => Auxiliary530.sum_attach L A B.val (a B.val))).trans ?_
    rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B x => ENNReal.ofReal (attachWeight L A x) * a B x)]
    refine tsum_congr fun x => congrArg (_ * ·) (tsum_congr fun v => ?_)
    exact (hfClose ω A hA x x.2 v ((clusterOff_of_notMem x.2 ω).symm ▸ v.property)).symm
  refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  unfold g
  rw [lintegral_tsum]
  swap
  · intro x; exact (measurable_const.mul ((hm x).comp (measurable_closeAt A))).aemeasurable
  refine le_trans ?_ (mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL A) b)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  have e (ω : Ω) : clusterOff A ω x = cluster (closeAt A ω) x := clusterOff_of_notMem x.2 ω
  refine le_trans ?_ (hc A x x.2)
  exact le_of_eq (lintegral_congr fun ω => congrArg (fun B : Set Site => ∑' v : B, f (closeAt A ω) x v) (e ω).symm)

private theorem aux36_pair_marginals {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Ω → Site → Site → ℝ≥0∞) (hf : ∀ x y, Measurable fun ω => f ω x y)
    (hft : ∀ z ω x y, f (shiftConfig z ω) (x + z) (y + z) = f ω x y) :
    Auxiliary582.pairNorm L β (fun ω _ _ b x _ _ => f ω x b) =
        Auxiliary367.rows L β (fun ω A F => Auxiliary367.oneRow L A F (f ω)) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ∧
    Auxiliary582.pairNorm L β (fun ω _ _ _ _ c y => f ω c y) =
        Auxiliary367.rows L β (fun ω A F => Auxiliary367.oneRow L A F (f ω)) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  let g (ω : Ω) (A F : Set Site) := Auxiliary367.oneRow L A F (f ω)
  have mr (A F : Set Site) : Measurable fun ω => g ω A F := by
    unfold g Auxiliary367.oneRow
    exact Measurable.const_mul (Measurable.tsum fun _ => Measurable.tsum fun _ =>
      Measurable.const_mul (Measurable.tsum fun _ => hf _ _) _) _
  have hmt := Auxiliary538.pair_mt hb g (by
    intro z ω A B
    let e (D : Set Site) := Equiv.Set.image (· + z) D (add_left_injective z)
    have he (D : Set Site) (x : D) : (e D x).val = x.val + z := rfl
    unfold g Auxiliary367.oneRow Auxiliary367.size
    rw [(add_left_injective z).encard_image, ← (e A).tsum_eq]
    congr 1
    refine tsum_congr fun x => ?_
    rw [← (e B).tsum_eq]
    refine tsum_congr fun y => ?_
    rw [← (e B).tsum_eq]
    simp only [he, Auxiliary367.J, add_sub_add_right_eq_sub, hft]) (fun A B => mr A B)
  have he (A B : Set Site) (g : Auxiliary582.PairTest) (ω : Ω) :
      Auxiliary582.contact L g ω A B = Auxiliary537.one L A B (fun b y x c => g ω A B b x c y) := by
    unfold Auxiliary582.contact Auxiliary537.one Auxiliary367.J
    refine tsum_congr fun b => ?_
    calc
      _ = ∑' (x : A) (y : B) (c : B), ENNReal.ofReal (interaction L (c.val - x.val)) *
          g ω A B b x c y := tsum_congr fun _ => tsum_comm
      _ = _ := tsum_comm
  have hy (ω : Ω) (A B : Set Site) :
      Auxiliary582.contact L (fun ω _ _ _ _ c y => f ω c y) ω A B = g ω A B := by
    rw [he]
    exact Chord.one_y L A B (f ω)
  have hx (ω : Ω) (A B : Set Site) :
      Auxiliary582.contact L (fun ω _ _ b x _ _ => f ω x b) ω A B = g ω B A := by
    rw [he]
    exact Chord.one_x L A B (f ω)
  unfold Auxiliary582.pairNorm Auxiliary582.rawPair Auxiliary367.rows
  simp only [hx, hy]
  refine ⟨?_, rfl⟩
  exact congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) hmt.symm

-- Contract the two exterior contacts against the displacement weight.
private theorem aux36_contact_budget {L m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (U : Finset Site) (b c : Site) (f : Site → Site → ℝ≥0∞) {D A : ℝ≥0∞}
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ D)
    (hg : ∀ u v, f u v ≤ A * aux36_weight m ξ (v - u)) :
    Auxiliary1100.ct L U b c f ≤ A * D ^ 2 * aux36_weight m ξ (c - b) := by
  let W := aux36_weight m ξ
  let J := fun z => ENNReal.ofReal (interaction L z) * W z
  have hw (u v : Site) : W (v - u) ≤ W (c - b) * (W (u - b) * W (v - c)) := by
    have he : v - u = (c - b) + ((-(u - b)) + (v - c)) := by abel
    rw [he]
    exact (aux36_weight_add hξ _ _).trans (mul_le_mul' le_rfl
      ((aux36_weight_add hξ (-(u - b)) (v - c)).trans_eq (by rw [aux36_weight_neg])))
  calc
    _ ≤ ∑' (u : {u : Site // u ∉ U}) (v : {v : Site // v ∉ U}),
        A * W (c - b) * (J (u.val - b) * J (v.val - c)) := by
      refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
      rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
      exact (mul_le_mul' le_rfl ((hg u v).trans (mul_le_mul' le_rfl (hw u v)))).trans_eq (by dsimp [J]; ac_rfl)
    _ ≤ ∑' (u : Site) (v : Site), A * W (c - b) * (J (u - b) * J (v - c)) := by
      refine (tsum_le_tsum fun u => ?_).trans (Auxiliary581.tsum_subtype_le
        (fun u : Site => ∑' v : Site, A * W (c - b) * (J (u - b) * J (v - c))) {x | x ∉ U})
      exact Auxiliary581.tsum_subtype_le
        (fun v : Site => A * W (c - b) * (J (u.val - b) * J (v - c))) {x | x ∉ U}
    _ ≤ _ := by
      calc
        _ = A * W (c - b) * ((∑' z, J z) * ∑' z, J z) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_left (f := fun v : Site => J (v - c)),
            Auxiliary581.tsum_sub_right J c, ENNReal.tsum_mul_right (f := fun u : Site => A * W (c - b) * J (u - b)),
            ENNReal.tsum_mul_left (f := fun u : Site => J (u - b)), Auxiliary581.tsum_sub_right J b]
        _ ≤ A * W (c - b) * (D * D) := mul_le_mul' le_rfl (mul_le_mul' hJ hJ)
        _ = _ := by ring

private theorem aux36_path_budget_of_row {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (M : Auxiliary580.T n → ℝ≥0∞) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ A, Auxiliary1100.row L f A ≤ B * M A) :
    aux36_path_budget L β f ≤ B * Auxiliary582.pathSum L β n (fun A => pathWeight L A * M A) := by
  unfold aux36_path_budget Auxiliary582.pathSum
  refine le_trans (b := rootBracket L β (fun ω K => B *
    ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
      pathWeight L A.val * M A.val)) ?_ ?_
  · rw [Auxiliary1100.path_eq hb]
    apply lintegral_mono
    intro ω
    apply ENNReal.div_le_div_right
    change (∑' A : Auxiliary1100.arg n ω, pathWeight L A.val * Auxiliary1100.row L f A.val) ≤
      B * ∑' A : Auxiliary1100.arg n ω, pathWeight L A.val * M A.val
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun A => (mul_le_mul_right (h A.val) _).trans_eq (by ac_rfl)
  · simp only [rootBracket, mul_div_assoc]
    rw [lintegral_const_mul' _ _ hB]

private theorem aux36_row_budget {n L m : ℕ} [NeZero n] {ξ : ℝ} (hξ : 0 < ξ)
    (f : Auxiliary580.T n → Site → Site → ℝ≥0∞) {D A : ℝ≥0∞}
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ D)
    (M : Auxiliary580.T n → ℝ≥0∞)
    (hf : ∀ U u v, f U u v ≤ A * M U * aux36_weight m ξ (v - u))
    (U : Auxiliary580.T n) :
    Auxiliary1100.row L f U ≤ A * D ^ 2 * (Auxiliary582.ends (aux36_weight m ξ) U * M U) := by
  simp only [Auxiliary1100.row, ENNReal.coe_one, one_mul, Auxiliary582.ends, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  refine (aux36_contact_budget hξ _ b c _ hJ (hf U)).trans_eq ?_
  rw [← neg_sub c b, aux36_weight_neg]
  ac_rfl

private theorem aux36_pair_budget {n L m p : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hξ : 0 < ξ) (hp : 2 * (n - 1 + 2) ≤ p)
    {d C₀ R S : ℝ} (hd : 0 < d) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hG : 0 < flowG L β)
    (hbond : ∀ z, 0 < interaction L z → aux36_weight m ξ z ≤ ENNReal.ofReal d)
    (hm : ∀ A x, ∫⁻ ω, ∑' v : clusterOff A ω x,
        Auxiliary367.dist (clockScale L β) (closeAt A ω) x v ^ p ∂percolationMeasure L β ≤
      susceptibility L β * ENNReal.ofReal R)
    (hMass : ∑' z, twoPoint L β z * aux36_weight (m * p) ξ z ≤ ENNReal.ofReal (S * chiReal L β))
    (hY : Auxiliary367.pairs L β (fun A F => (mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≤
      ENNReal.ofReal C₀) :
    Auxiliary582.PairBound L β (aux36_weight m ξ) n d (C₀ + 2 * R + 2 * S) := by
  let G := flowG L β
  let χ := chiReal L β
  let W := aux36_weight m ξ
  let X (ω : Ω) (x y : Site) := Auxiliary367.dist (clockScale L β) ω x y
  let Y : Auxiliary582.PairTest := fun _ A F _ _ _ _ => mergeRate L A F / ENNReal.ofReal (G * χ)
  let X₁ : Auxiliary582.PairTest := fun ω _ _ b x _ _ => X ω x b
  let X₂ : Auxiliary582.PairTest := fun ω _ _ _ _ c y => X ω c y
  let W₁ : Auxiliary582.PairTest := fun _ _ _ b x _ _ => W (b - x)
  let W₂ : Auxiliary582.PairTest := fun _ _ _ _ _ c y => W (y - c)
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hsw := Auxiliary631.switchingFactor_pos hL hb₀
  have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsw
  have hχe : susceptibility L β = ENNReal.ofReal χ := by
    unfold χ
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hx (x y : Site) : Measurable fun ω => X ω x y :=
    (measurable_of_countable (fun q : ℕ => ENNReal.ofReal ((q : ℝ) / clockScale L β))).comp
      (Auxiliary107.pivotalDist_measurable x y)
  have hxp := aux36_single_mark hL hb hG (fun ω x y => X ω x y ^ p)
    (fun x y => (hx x y).pow_const _) (by
      intro ω A hA x hx y hy
      unfold X Auxiliary367.dist
      rw [Auxiliary530.pivotalDist_closeAt ω A hA hx]) (fun A x _ => hm A x)
  have hxt := aux36_pair_marginals hb (fun ω x y => X ω x y ^ p)
    (fun x y => (hx x y).pow_const _) (by intro z ω x y; simp only [X, Auxiliary367.dist, Auxiliary533.pivotal_shift])
  have hxm : Auxiliary582.pairNorm L β (fun ω A F b x c y => X₁ ω A F b x c y ^ p) +
      Auxiliary582.pairNorm L β (fun ω A F b x c y => X₂ ω A F b x c y ^ p) ≤ ENNReal.ofReal (2 * R / G) := by
    unfold X₁ X₂
    rw [hxt.1, hxt.2]
    exact (add_le_add hxp hxp).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  have hsMass (A : Finset Site) (x : Site) :
      (∫⁻ ω, ∑' v : clusterOff A ω x, W (v.val - x) ^ p ∂percolationMeasure L β) ≤
        susceptibility L β * ENNReal.ofReal S := by
    have hm (v : Site) : MeasurableSet {ω : Ω | v ∈ clusterOff A ω x} :=
      (Auxiliary47.measurable_clusterOff' A x) (measurableSet_mem v)
    have e (ω : Ω) :
        (∑' v : clusterOff A ω x, W (v.val - x) ^ p) =
          ∑' v : Site, {η : Ω | v ∈ clusterOff A η x}.indicator (fun _ => W (v-x) ^ p) ω := by
      rw [tsum_subtype (clusterOff A ω x) (fun v : Site => W (v - x) ^ p)]
      exact tsum_congr fun v => rfl
    simp_rw [e]
    rw [lintegral_tsum (fun v => (measurable_const.indicator (hm v)).aemeasurable)]
    simp_rw [lintegral_indicator_const (hm _), mul_comm (W _ ^ p), show ∀ v,
      W v ^ p = aux36_weight (m * p) ξ v from aux36_weight_pow m p ξ hξ.le]
    change (∑' z, twoPointOff L β A x z * aux36_weight (m * p) ξ (z - x)) ≤ _
    refine (tsum_le_tsum (fun v => mul_le_mul_left (Auxiliary227.twoPointOff_le_twoPoint L β A x v) _)).trans ?_
    rw [Auxiliary581.tsum_sub_right (fun z => twoPoint L β z * aux36_weight (m * p) ξ z) x, hχe,
      ← ENNReal.ofReal_mul hχ.le, mul_comm χ]
    exact hMass
  have hwp := aux36_single_mark hL hb hG (fun _ x y => W (y - x) ^ p)
    (fun _ _ => measurable_const) (fun _ _ _ _ _ _ _ => rfl) (fun A x _ => hsMass A x)
  have hwt := aux36_pair_marginals hb (fun _ x y => W (y - x) ^ p)
    (fun _ _ => measurable_const) (by intro z ω x y; rw [add_sub_add_right_eq_sub])
  have hwm : Auxiliary582.pairNorm L β (fun ω A F b x c y => W₁ ω A F b x c y ^ p) +
      Auxiliary582.pairNorm L β (fun ω A F b x c y => W₂ ω A F b x c y ^ p) ≤ ENNReal.ofReal (2 * S / G) := by
    unfold W₁ W₂
    rw [hwt.1, hwt.2]
    exact (add_le_add hwp hwp).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  have hy : Auxiliary582.pairNorm L β (fun ω A F b x c y => Y ω A F b x c y ^ 2) ≤ ENNReal.ofReal C₀ := by
    have e (ω : Ω) (A F : Set Site) : Auxiliary582.contact L (fun ω A F b x c y => Y ω A F b x c y ^ 2) ω A F =
        Auxiliary367.size A * Auxiliary367.size F * mergeRate L A F * (Y ω A F 0 0 0 0 ^ 2) := by
      unfold Auxiliary582.contact Y
      simp only [ENNReal.tsum_set_const, ENNReal.tsum_mul_right]
      unfold Auxiliary367.size mergeRate
      simp only [ENNReal.tsum_mul_left]
      ac_rfl
    unfold Auxiliary582.pairNorm Auxiliary582.rawPair Auxiliary367.pairs Auxiliary367.rows at *
    simp_rw [e]
    exact hY
  have hsG := Real.sqrt_pos.mpr hG
  intro a b hab
  have hg := Auxiliary582.pair_product_bound hb Y X₁ X₂ W₁ W₂
    (fun _ _ _ _ _ _ => measurable_const) (fun _ _ b x _ _ => hx x b) (fun _ _ _ _ c y => hx c y)
    (fun _ _ _ _ _ _ => measurable_const) (fun _ _ _ b x _ _ => aux36_weight_one m hξ (b - x))
    (a := a) (b := b) (p := p) (by omega) (r := ENNReal.ofReal (Real.sqrt G))
    (ENNReal.ofReal_pos.mpr hsG).ne' ENNReal.ofReal_ne_top hy hxm hwm
  have hx₁ (ω : Ω) (b x : Site) : X ω x b = ENNReal.ofReal
      ((pivotalDist ω b x : ℝ) / clockScale L β) := by
    unfold X Auxiliary367.dist
    rw [Auxiliary1300.reverse_dist]
  have hw₁ (b x : Site) : W (b - x) = W (x - b) := by
    rw [← neg_sub x b]
    exact aux36_weight_neg _
  have eqX₁ (ω : Ω) (A F : Set Site) (b x c y : Site) :
      X₁ ω A F b x c y = ENNReal.ofReal ((pivotalDist ω b x : ℝ) / clockScale L β) :=
    hx₁ ω b x
  have eqX₂ (ω : Ω) (A F : Set Site) (b x c y : Site) :
      X₂ ω A F b x c y = ENNReal.ofReal ((pivotalDist ω c y : ℝ) / clockScale L β) := rfl
  have eqW₁ (ω : Ω) (A F : Set Site) (b x c y : Site) : W₁ ω A F b x c y = W (x - b) := hw₁ b x
  simp only [Y, eqX₁, eqX₂, eqW₁, W₂] at hg
  refine (Auxiliary582.scale_pair_bound L β a b W hd.le (aux36_weight_add hξ)
    aux36_weight_neg hbond hG hχ hsw).trans (mul_le_mul' le_rfl (hg.trans_eq ?_))
  rw [← ENNReal.ofReal_inv_of_pos hsG, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R / G) (by positivity : 0 ≤ 2 * S / G),
    ← ENNReal.ofReal_mul hsG.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hsq : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG.le
  have he : Real.sqrt G * (2 * R / G + 2 * S / G) = (2 * R + 2 * S) / Real.sqrt G := by
    rw [← add_div, ← mul_div_assoc]
    apply (div_eq_div_iff hG.ne' hsG.ne').mpr
    calc
      _ = (2 * R + 2 * S) * (Real.sqrt G ^ 2) := by ring
      _ = _ := by rw [hsq]
  rw [he]
  ring

private theorem aux36_chord_mass {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ}
    (hξ : 0 < ξ) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hsw : Auxiliary556.Switch L β)
    (ha : 0 < switchingFactor L β) {d E S : ℝ} (hd : 0 < d) (hS : 0 ≤ S)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ ENNReal.ofReal d)
    (hMass : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ ENNReal.ofReal (S * chiReal L β))
    (hp : Auxiliary582.PairBound L β (aux36_weight m ξ) n d E) :
    aux36_path_budget (n := n) L β (fun A u v => aux36_deficit_cost L β m ξ (pathUnion A) u v *
      Auxiliary1100.chords L A) ≤
        ENNReal.ofReal (((n : ℝ) ^ 2 * d ^ 3 * S ^ 2 * E) * chiReal L β ^ (n+3) *
          flowG L β ^ ((n : ℝ) - 1 / 2)) := by
  let G := flowG L β
  let χ := chiReal L β
  let W := aux36_weight m ξ
  let R := if 2 ≤ n then ENNReal.ofReal ((G * χ) ^ (n-2) * d * (G * χ) * (G * χ ^ 2)) *
    ENNReal.ofReal (E / Real.sqrt G) else 0
  have h (j l : Fin n) (hl : j < l) :
      Auxiliary582.pathSum L β n (fun A => pathWeight L A * Auxiliary582.ends W A * mergeRate L (A j) (A l)) ≤ R := by
    unfold R
    rw [ite_eq_left (by omega : 2 ≤ n)]
    obtain ⟨a,b,heq,hj⟩ : ∃ a b : ℕ, n = a+1+b+1 ∧ j.val = a := ⟨j.val,n-j.val-2,by omega,rfl⟩
    subst n
    refine (Auxiliary582.switched hsw W j l hj hl).trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (pow_nonneg ha.le _),
      ← pow_add, show a+1+b+1-2 = a+b by omega]
    exact (mul_le_mul' le_rfl (Auxiliary582.pair_reduce hb W a b)).trans (hp a b (by omega))
  have hu := Auxiliary536.sum_chords_le L β (fun A : Auxiliary580.T n => pathWeight L A * Auxiliary582.ends W A) R h
  let B := ENNReal.ofReal (S * χ) ^ 2 * ENNReal.ofReal d ^ 2
  have hh := aux36_path_budget_of_row hb _ (fun A => Auxiliary582.ends W A * Auxiliary1100.chords L A)
    (B := B) (by unfold B; finiteness) (by
      intro A
      exact aux36_row_budget (n := n) hξ _ hJ (fun A => Auxiliary1100.chords L A) (fun F u v =>
        (mul_le_mul' (aux36_deficit_budget hξ (pathUnion F) u v hMass) (le_refl (Auxiliary1100.chords L F))).trans_eq (by ac_rfl)) A)
  refine hh.trans ((mul_le_mul_right (by simpa only [Auxiliary582.pathSum, Auxiliary1100.chords, ← mul_assoc] using hu) _).trans ?_)
  unfold R B
  split
  next h2 =>
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hd.le,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Auxiliary582.chord_powers (Nat.sub_add_cancel h2) hG]
  · simp

private noncomputable def aux36_domain_cost (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ)
    (F : Finset Site) (u v : Site) :=
  Auxiliary1300.row L β F (fun C => ∑' z, ∑' y, aux36_weight m ξ (y - z) *
    ENNReal.ofReal (Auxiliary582.diff L β F C u z v y))

private theorem aux36_domain_mass {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hξ : 0 < ξ) {d E S : ℝ} (hd : 0 < d) (hS : 0 ≤ S)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z ≤ ENNReal.ofReal d)
    (hMass : ∑' z, twoPoint L β z * aux36_weight m ξ z ≤ ENNReal.ofReal (S * chiReal L β))
    (hp : Auxiliary582.PairBound L β (aux36_weight m ξ) n d E) :
    aux36_path_budget (n := n) L β (fun A u v => aux36_domain_cost L β m ξ (pathUnion A) u v) ≤
      ENNReal.ofReal ((2 * d ^ 2 * S * E) * chiReal L β ^ (n + 3) * flowG L β ^ ((n : ℝ) + 1 / 2)) := by
  let W := aux36_weight m ξ
  let a := ENNReal.ofReal (d * (S * chiReal L β))
  let ψ (F : Finset Site) (b c : Site) := Auxiliary1300.row L β F (Auxiliary582.hits L W b c)
  have hcol :=
    ((path_switching_collapse_identity_of_inputs
      (fun _ hL _ hb₀ hb => switching_lemma hL hb₀ hb)
      (path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ => pivotal_path_order))
      L hL β hb₀ hb n).1 (fun F b c _ => ψ F b c)
      ⟨fun _ _ _ => measurable_const, fun F b c _ x => Auxiliary582.hits_tr hb W F b c x⟩).1
  simp only [mul_one] at hcol
  have hc (F : Finset Site) (b c : Site) :
      Auxiliary1100.ct L F b c (aux36_domain_cost L β m ξ F) ≤ a * ψ F b c := by
    have he (C : Finset Site) :
        Auxiliary582.charge L W b c (Auxiliary582.loss L β F) C =
          Auxiliary582.total L b c (fun u v => ∑' z, ∑' y, W (y - z) * ENNReal.ofReal (Auxiliary582.diff L β F C u z v y)) := by
      have hweight (z : Site) : 0 ≤ (1 + ‖latticeEuclid z‖ / ξ) ^ m := by positivity
      have hmul (z : Site) (r : ℝ) :
          ENNReal.ofReal (((1 + ‖latticeEuclid z‖ / ξ) ^ m) * r) = W z * ENNReal.ofReal r :=
        ENNReal.ofReal_mul (hweight z)
      rw [show W = fun z => ENNReal.ofReal ((1 + ‖latticeEuclid z‖ / ξ) ^ m) from rfl,
        Auxiliary582.reorder (L := L) (β := β) _ hweight]
      congr 1
      funext u v
      unfold Auxiliary582.mass
      simp only [hmul]
      rfl
    refine le_trans (b := Auxiliary1300.row L β F (Auxiliary582.charge L W b c (Auxiliary582.loss L β F))) ?_ ?_
    · simp only [funext he, Auxiliary582.total, Auxiliary1300.row_tsum hb, Auxiliary1300.row_mul hb, Auxiliary1100.ct, aux36_domain_cost]
      refine le_trans ?_ (Auxiliary581.tsum_subtype_le _ {u | u ∉ F})
      refine tsum_le_tsum fun u => le_trans ?_ (Auxiliary581.tsum_subtype_le _ {v | v ∉ F})
      refine tsum_le_tsum fun v => ?_
      rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
    · rw [show a = ENNReal.ofReal d * ENNReal.ofReal (S * chiReal L β) from ENNReal.ofReal_mul hd.le]
      exact Auxiliary582.budget hb (aux36_weight_add hξ) aux36_weight_neg hMass hJ F b c (aux36_deletion_bound hb F b c)
  refine (aux36_path_budget_of_row hb _ (fun A => ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ψ (pathUnion A) b c)
    (B := a) ENNReal.ofReal_ne_top (by
      intro A
      simp only [Auxiliary1100.row, ENNReal.coe_one, one_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hc _ b c)).trans ?_
  change a * Auxiliary582.pathSum L β n _ ≤ _
  have hseed : Auxiliary582.pathSum L β n (fun A => pathWeight L A *
      ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ψ (pathUnion A) b c) = Auxiliary582.seeded L β W n := hcol
  rw [hseed, Auxiliary582.seeded, Auxiliary582.row_hit hb, mul_left_comm (ENNReal.ofReal _) 2]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hp (n-1) 0 le_rfl))).trans_eq ?_
  unfold a
  rw [Nat.add_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity),
    Auxiliary582.assemble_powers (Nat.sub_add_cancel (show 1 ≤ n from NeZero.one_le)) hG]

end
end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
