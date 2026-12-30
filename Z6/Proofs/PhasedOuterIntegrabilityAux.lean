module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.PhasedOuterIntegrabilityAux2
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Outer variation of a phased deficit path

The exterior intensity is fixed while the clusters in the path vary.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary877

abbrev Wave := EuclideanSpace ℝ (Fin 6)
private theorem deficit_norm_le (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (k : Wave) (u z v y : Site) :
    ‖F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)‖ ≤
      (twoPoint L β (z - u)).toReal * (twoPoint L β (y - v)).toReal := by
  have ht (x w : Site) : (twoPointOff L β U x w).toReal ≤
      (twoPoint L β (w - x)).toReal := by
    apply ENNReal.toReal_mono (twoPoint_ne_top L β _)
    rw [← Auxiliary13.percolationMeasure_mem_cluster L β x w]
    exact measure_mono (fun _ h => Auxiliary47.clusterOff_subset_cluster U _ x h)
  rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Auxiliary47.vertexDeficit_nonneg L β U u z v y)]
  unfold vertexDeficit
  rw [ENNReal.toReal_mul]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (mul_le_mul (ht u z) (ht v y) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
private theorem phased_vertex_norm_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (k : Wave) (u v : Site) :
    ‖∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)‖ ≤
      (chiReal L β) ^ 2 := by
  have hs (x : Site) : Summable fun w => (twoPoint L β (w - x)).toReal :=
    (Equiv.subRight x).summable_iff.mpr (summable_twoPoint_toReal hβ)
  have hsum (x : Site) : (∑' w, (twoPoint L β (w - x)).toReal) = chiReal L β := by
    calc
      _ = ∑' w, (twoPoint L β w).toReal :=
        (Equiv.subRight x).tsum_eq (fun w => (twoPoint L β w).toReal)
      _ = chiReal L β := by
        rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint]
        exact (chiReal_coe L β).symm
  have hb (z : Site) :
      ‖∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)‖ ≤
        (twoPoint L β (z - u)).toReal * chiReal L β := by
    have hu := (hs v).mul_left ((twoPoint L β (z - u)).toReal)
    have hd := Summable.of_nonneg_of_le
      (fun y => norm_nonneg (F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)))
      (deficit_norm_le L β U k u z v) hu
    refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum
      (deficit_norm_le L β U k u z v) hu).trans_eq ?_)
    rw [tsum_mul_left, hsum]
  have hu := (hs u).mul_right (chiReal L β)
  have hd := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hu
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum hb hu).trans_eq ?_)
  rw [tsum_mul_right, hsum, pow_two]
private theorem phased_end_sum (L : ℕ) (β : ℝ≥0) (A B U : Finset Site) (k : Wave)
    (S T : Finset Site) (hA : ∀ u ∉ S, attachWeight L A u = 0)
    (hB : ∀ v ∉ T, attachWeight L B v = 0) :
    phasedPathEndDeficit L β A B U k =
      ∑ u ∈ S, ∑ v ∈ T, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
        ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ) := by
  unfold phasedPathEndDeficit
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := T) ?_
    intro v hv
    rw [hB v hv, mul_zero,
      Complex.ofReal_zero, zero_mul]
  · intro u hu
    simp [hA u hu]
private theorem attachWeight_union (L : ℕ) {A B : Finset Site}
    (hAB : Disjoint A B) (x : Site) :
    attachWeight L (A ∪ B) x = attachWeight L A x + attachWeight L B x :=
  Finset.sum_union hAB
private theorem attachWeight_support (L : ℕ) (A S : Finset Site)
    (h : Auxiliary47.attachCandidates L A ⊆ S) :
    ∀ x ∉ S, attachWeight L A x = 0 :=
  fun x hx => Auxiliary47.attachWeight_zero_of_notMem L A x (fun ha => hx (h ha))
private theorem attachWeight_sum_le (L : ℕ) (hL : 1 ≤ L) (A S : Finset Site) :
    ∑ u ∈ S, attachWeight L A u ≤ A.card := by
  have hrow (a : Site) : (∑ u ∈ S, interaction L (u - a)) ≤ 1 := by
    have hs : Summable fun u : Site => interaction L (u - a) :=
      (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
    have hr : (∑' u : Site, interaction L (u - a)) = 1 := by
      calc
        _ = ∑' u : Site, interaction L u := (Equiv.subRight a).tsum_eq (interaction L)
        _ = 1 := by rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    exact (hs.sum_le_tsum S (fun u _ => Bridge.interaction_nonneg L (u - a))).trans_eq hr
  unfold attachWeight
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := A) fun a _ => hrow a)

/-- The exterior contraction grows at most linearly in each endpoint size. -/
theorem phased_end_norm_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B U : Finset Site) (k : Wave) :
    ‖phasedPathEndDeficit L β A B U k‖ ≤
      (A.card : ℝ) * B.card * (chiReal L β)^2 := by
  let S := Auxiliary47.attachCandidates L A
  let T := Auxiliary47.attachCandidates L B
  let K (u v : Site) :=
    ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
  rw [phased_end_sum L β A B U k S T
    (attachWeight_support L A S (Finset.Subset.refl S))
    (attachWeight_support L B T (Finset.Subset.refl T))]
  change ‖∑ u ∈ S, ∑ v ∈ T, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * K u v‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ S, ∑ v ∈ T, attachWeight L A u * attachWeight L B v * (chiReal L β)^2 := by
      refine Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L B v))]
      exact mul_le_mul_of_nonneg_left (phased_vertex_norm_le hβ U k u v)
        (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L B v))
    _ = (∑ u ∈ S, attachWeight L A u) * (∑ v ∈ T, attachWeight L B v) * (chiReal L β)^2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      · exact Finset.sum_nonneg fun v _ => attachWeight_nonneg L B v
      · exact attachWeight_sum_le L hL A S
      · exact attachWeight_sum_le L hL B T
theorem path_union_insert {n : ℕ} (j : Fin (n+1)) (A : Path n) (B : Finset Site) :
    pathUnion (j.insertNth B A) = pathUnion A ∪ B := by
  ext x
  simp only [pathUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Fin.exists_iff_succAbove j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, or_comm]

theorem path_weight_consecutive (L n : ℕ) (A : Path (n+1)) :
    pathWeight L A = ∏ j : Fin n, mergeRate L (A j.castSucc) (A j.succ) := by
  classical
  unfold pathWeight
  rw [Fin.rev_zero]
  symm
  refine Finset.prod_bij (fun j _ => j.castSucc) (fun j _ =>
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.castSucc_injective _ h) ?_ ?_
  · intro j hj
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
    exact ⟨l, Finset.mem_univ _, by simpa using hl⟩
  · intro j _
    have h : finRotate (n+1) j.castSucc = j.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))
    rw [h]

/-- The merger rates from disjoint path members add to the rate from their union. -/
theorem path_union_rate (L : ℕ) (hL : 1 ≤ L) {n : ℕ} (A : Path n)
    (hd : Pairwise (Function.onFun Disjoint A)) (Y : Set Site) :
    (mergeRate L (pathUnion A) Y).toReal = ∑ j, (mergeRate L (A j) Y).toReal := by
  have hw (x : Site) : attachWeight L (pathUnion A) x = ∑ j, attachWeight L (A j) x := by
    unfold attachWeight pathUnion
    exact Finset.sum_biUnion (fun j _ l _ h => hd h)
  have he : mergeRate L (pathUnion A) Y = ∑ j, mergeRate L (A j) Y := by
    simp_rw [Auxiliary49.mergeRate_finite_left, hw,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => attachWeight_nonneg L (A j) _)]
    exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
  rw [he, ENNReal.toReal_sum]
  exact fun j _ => ne_top_of_le_ne_top (by finiteness) (Auxiliary243.mergeRate_le_card hL _ _)
private theorem rate_union_left (L : ℕ) (hL : 1 ≤ L) {A B C : Finset Site}
    (hAB : Disjoint A B) :
    (mergeRate L (A ∪ B : Finset Site) C).toReal =
      (mergeRate L A C).toReal + (mergeRate L B C).toReal := by
  have he : mergeRate L (A ∪ B : Finset Site) C = mergeRate L A C + mergeRate L B C := by
    simp only [Auxiliary49.mergeRate_finite_left, attachWeight_union L hAB, ENNReal.ofReal_add
      (attachWeight_nonneg L A _) (attachWeight_nonneg L B _), tsum_add]
  rw [he, ENNReal.toReal_add (ne_top_of_le_ne_top (by finiteness) (Auxiliary243.mergeRate_le_card hL A C))
    (ne_top_of_le_ne_top (by finiteness) (Auxiliary243.mergeRate_le_card hL B C))]
private theorem off_rate_sum_le {L : ℕ} (hL : 1 ≤ L) (U : Finset Site) (ω : Config) :
    (∑' Y : clustersOff U ω, mergeRate L U Y) ≤ (U.card : ℝ≥0∞) := by
  simp_rw [Auxiliary49.mergeRate_finite_left]
  rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun _ x => ENNReal.ofReal (attachWeight L U x))]
  exact Auxiliary47.attachWeight_tsum_le_card hL U
private theorem off_rate_sum_toReal {L : ℕ} (hL : 1 ≤ L) (U : Finset Site) (ω : Config) :
    Summable (fun Y : clustersOff U ω => (mergeRate L U Y).toReal) ∧
      (∑' Y : clustersOff U ω, (mergeRate L U Y).toReal) ≤ U.card := by
  have hsum := off_rate_sum_le hL U ω
  have hfin : (∑' Y : clustersOff U ω, mergeRate L U Y) ≠ ⊤ := ne_top_of_le_ne_top
    (by finiteness : (U.card : ℝ≥0∞) ≠ ⊤) hsum
  refine ⟨ENNReal.summable_toReal hfin, ?_⟩
  rw [← ENNReal.tsum_toReal_eq (f := fun Y : clustersOff U ω => mergeRate L U Y)
    fun Y => (Auxiliary243.mergeRate_le_card hL U Y).trans_lt
    (by finiteness : (U.card : ℝ≥0∞) < ⊤) |>.ne]
  simpa using ENNReal.toReal_mono (by finiteness : (U.card : ℝ≥0∞) ≠ ⊤) hsum
private theorem sum_off_norm_le {L : ℕ} (hL : 1 ≤ L) (U : Finset Site) (ω : Config)
    (g : Finset Site → ℂ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ Y, ‖g Y‖ ≤ B) :
    ‖∑' Y : clustersOff U ω, (mergeRate L U Y).toReal * finLift g Y‖ ≤
      (U.card : ℝ) * B := by
  obtain ⟨hs, hb⟩ := off_rate_sum_toReal hL U ω
  have hp (Y : clustersOff U ω) :
      ‖(mergeRate L U Y).toReal * finLift g Y‖ ≤ (mergeRate L U Y).toReal * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    unfold finLift
    split
    · exact hg _
    · simpa only [norm_zero] using hB
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp (hs.mul_right B)
  exact (norm_tsum_le_tsum_norm hn).trans
    (((hn.tsum_le_tsum hp (hs.mul_right B)).trans_eq (tsum_mul_right)).trans
      (mul_le_mul_of_nonneg_right hb hB))
private theorem chord_rate_le {L n : ℕ} (hL : 1 ≤ L) {A : Path n} {Q : Finset Site}
    (hA : ∀ j, A j ⊆ Q) :
    (∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal) ≤
      (n : ℝ)^2 * Q.card := by
  have hrate (j l : Fin n) : (mergeRate L (A j) (A l)).toReal ≤ Q.card := by
    simpa using ENNReal.toReal_mono (by finiteness : (Q.card : ℝ≥0∞) ≠ ⊤)
      ((Auxiliary243.mergeRate_le_card hL (A j) (A l)).trans (by exact_mod_cast Finset.card_le_card (hA j)))
  calc
    _ ≤ ∑ j : Fin n, ∑ _l ∈ Finset.univ.filter (j < ·), (Q.card : ℝ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hrate j l
    _ ≤ ∑ _j : Fin n, ∑ _l : Fin n, (Q.card : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := by rw [pow_two]; simp [mul_assoc]

/-- The chord and domain-change kernels give integrable rooted path sums. -/
theorem outer_remainders_integrable (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] (k : Wave) :
    let μ := percolationMeasure L β
    let F (A : Path n) (U : Finset Site) (k : Wave) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Path n) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Wave) (A : Path n) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Wave) (A : Path n) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : Path n → ℂ) := F16.pathSum L n f
    let integH (f : Path n → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    integH (Ch k) ∧ integH (DD k) := by
  intro μ F chordRates Ch DD branchH integH
  have hEnd (A : Path n) (U : Finset Site) :
      ‖F A U k‖ ≤ (A 0).card * ((A (Fin.rev 0)).card : ℝ) * chiReal L β ^ 2 :=
    phased_end_norm_le hL hβ _ _ _ _
  constructor
  · apply integrable_path_row hL hβ (Ch k) (C := (n : ℝ)^2 * chiReal L β ^ 2)
      (by positivity) 3
    intro Q A hA
    change ‖F A (pathUnion A) k * (chordRates A : ℂ)‖ ≤ _
    have hc : 0 ≤ chordRates A := Finset.sum_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      _ ≤ ((A 0).card * ((A (Fin.rev 0)).card : ℝ) * chiReal L β ^ 2) *
            ((n : ℝ)^2 * Q.card) :=
        mul_le_mul (hEnd A (pathUnion A)) (chord_rate_le hL hA) hc (by positivity)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (show ((A 0).card : ℝ) ≤ Q.card by exact_mod_cast Finset.card_le_card (hA 0))
              (show ((A (Fin.rev 0)).card : ℝ) ≤ Q.card by
                exact_mod_cast Finset.card_le_card (hA (Fin.rev 0))) (by positivity) (by positivity))
            (sq_nonneg (chiReal L β))) (show 0 ≤ (n : ℝ)^2 * Q.card by positivity) using 1; ring
  · apply integrable_path_row hL hβ (DD k) (C := (2 * n : ℝ) * chiReal L β ^ 2)
      (by positivity) 3
    intro Q A hA
    let U := pathUnion A
    let M := (A 0).card * ((A (Fin.rev 0)).card : ℝ) * chiReal L β ^ 2
    have hU : U.card ≤ n * Q.card := by
      dsimp [U, pathUnion]
      simpa using Finset.card_biUnion_le_card_mul Finset.univ A Q.card
        (fun j _ => Finset.card_le_card (hA j))
    have hg (Y : Finset Site) : ‖F A (U ∪ Y) k - F A U k‖ ≤ 2 * M :=
      (norm_sub_le ..).trans ((add_le_add (hEnd A _) (hEnd A _)).trans_eq (two_mul M).symm)
    have hi : ‖DD k A‖ ≤ (U.card : ℝ) * (2*M) := by
      have h := norm_integral_le_of_norm_le_const (μ := percolationMeasure L β)
        (ae_of_all _ (fun ω => sum_off_norm_le hL U ω _ (by dsimp [M]; positivity) hg))
      simpa only [probReal_univ, mul_one] using h
    have hm : M ≤ (Q.card : ℝ)^2 * chiReal L β ^ 2 := by
      dsimp [M]
      rw [pow_two (Q.card : ℝ)]
      gcongr <;> exact hA _
    calc
      _ ≤ (U.card : ℝ) * (2*M) := hi
      _ ≤ ((n : ℝ) * Q.card) * (2 * ((Q.card : ℝ)^2 * chiReal L β ^ 2)) := by
        gcongr
        exact_mod_cast hU
      _ = _ := by ring

private def chain {X R : Type*} [Mul R] (w : X → X → R) (v : X) :
    X → List X → R
  | u, [] => w u v
  | u, a :: A => w u a * chain w v a A
private theorem chain_append {X R : Type*} [Semigroup R] (w : X → X → R)
    (u v a : X) (P S : List X) :
    chain w v u (P ++ a :: S) = chain w a u P * chain w v a S := by
  induction P generalizing u <;> simp [chain, *, mul_assoc]
private theorem ofFn_insert {X : Type*} {n : ℕ} (j : Fin (n+1)) (a : X)
    (A : Fin n → X) :
    List.ofFn (j.insertNth a A) = (List.ofFn A).take j ++ a :: (List.ofFn A).drop j := by
  induction n with
  | zero => rw [show j = 0 from Fin.ext (by omega)]; simp [Fin.insertNth_zero', List.ofFn_succ]
  | succ n ih =>
    refine Fin.cases ?_ (fun p => ?_) j
    · simp [Fin.insertNth_zero', List.ofFn_succ]
    · conv_lhs => rw [← Fin.cons_self_tail A, Fin.insertNth_succ_cons]
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, ih]
      rw [List.ofFn_succ]
      rfl
private theorem chain_ofFn {X R : Type*} [CommMonoid R] (w : X → X → R) {n : ℕ}
    (u v : X) (A : Fin (n+1) → X) :
    chain w v u (List.ofFn A) =
      w u (A 0) * ((∏ j : Fin n, w (A j.castSucc) (A j.succ)) * w (A (Fin.last n)) v) := by
  induction n generalizing u with
  | zero => simp [List.ofFn_succ, chain]
  | succ n ih =>
    rw [List.ofFn_succ, chain, ih, Fin.prod_univ_succ]
    simp [mul_assoc]

/-- Splitting the two incident factors at one position gives the two orders
of the longer chain, together with the two same-side increments. -/
private theorem chain_merge {X R : Type*} [CommRing R] (w : X → X → R)
    (u v a b c : X) (P S : List X) (K K₁ K₂ : R) (hs : w a b = w b a)
    (hL : ∀ x, w x c = w x a + w x b) (hR : ∀ x, w c x = w a x + w b x) :
    w a b * (chain w v u (P ++ c :: S) * K -
      chain w v u (P ++ a :: S) * K₁ - chain w v u (P ++ b :: S) * K₂) =
      (chain w v u (P ++ a :: b :: S) * K + w a b * chain w v u (P ++ a :: S) * (K-K₁)) +
      (chain w v u (P ++ b :: a :: S) * K + w b a * chain w v u (P ++ b :: S) * (K-K₂)) := by
  have hl (x : X) : chain w c x P = chain w a x P + chain w b x P := by
    induction P generalizing x <;> simp [chain, *, mul_add]
  have hr : chain w v c S = chain w v a S + chain w v b S := by
    cases S <;> simp [chain, hR, add_mul]
  simp only [chain_append, hl, hr, ← hs]
  simp only [show chain w v a (b :: S) = w a b * chain w v b S from rfl,
    show chain w v b (a :: S) = w b a * chain w v a S from rfl, ← hs]
  ring

private theorem chain_pathRate (L : ℕ) {r : ℕ} (A : Path (r+1)) (u v : Site) :
    chain (fun S T : Finset Site => (mergeRate L S T).toReal) {v} {u} (List.ofFn A) =
      (pathWeight L A).toReal * attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v := by
  have hs (S : Finset Site) (x : Site) :
      (mergeRate L S ({x} : Finset Site)).toReal = attachWeight L S x := by
    have h := Finset.tsum_subtype ({x} : Finset Site) (fun y => ENNReal.ofReal (attachWeight L S y))
    rw [congrArg ENNReal.toReal ((Auxiliary49.mergeRate_finite_left L S _).trans h)]
    simp [attachWeight_nonneg]
  rw [chain_ofFn, Auxiliary45.mergeRate_symm L ({u} : Finset Site) (A 0), hs, hs,
    path_weight_consecutive, ENNReal.toReal_prod, Fin.rev_zero]
  ring

private theorem real_path_score (L : ℕ) (β : ℝ≥0) {r : ℕ} (A : Path (r+1)) (U : Finset Site)
    (k : Wave) (S T : Finset Site)
    (h₁ : ∀ u ∉ S, attachWeight L (A 0) u = 0)
    (h₂ : ∀ v ∉ T, attachWeight L (A (Fin.rev 0)) v = 0)
    (q : ℂ →L[ℝ] ℝ) :
    (pathWeight L A).toReal * q (phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k) =
      ∑ u ∈ S, ∑ v ∈ T, chain (fun B C : Finset Site => (mergeRate L B C).toReal) {v} {u} (List.ofFn A) *
        q (∑' z, ∑' y, F16.latticePhase k (y-z) * (vertexDeficit L β U u z v y : ℂ)) := by
  rw [phased_end_sum L β _ _ _ _ S T h₁ h₂]
  simp only [map_sum, Finset.mul_sum, chain_pathRate]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← Complex.real_smul, map_smul, smul_eq_mul]
  ring

@[expose] noncomputable def finiteTuples {X : Type*} (r : ℕ) (P : Finset X) :
    Finset (Fin r → X) := (Fintype.piFinset fun _ => P).filter Function.Injective
theorem mem_finiteTuples {X : Type*} {P : Finset X} {r : ℕ} {A : Fin r → X} :
    A ∈ finiteTuples r P ↔ (∀ j, A j ∈ P) ∧ Function.Injective A := by
  simp only [finiteTuples, Finset.mem_filter, Fintype.mem_piFinset]
private theorem sum_tuple_pivot {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    {r : ℕ} (P : Finset X) (j : Fin (r + 1)) (g : (Fin (r + 1) → X) → R) :
    ∑ A ∈ finiteTuples (r + 1) P, g A =
      ∑ u ∈ P, ∑ A ∈ finiteTuples r (P.erase u), g (j.insertNth u A) := by
  classical
  rw [Finset.sum_sigma' P (fun u => finiteTuples r (P.erase u)) (fun u A => g (j.insertNth u A))]
  symm
  refine Finset.sum_bij (fun q _ => j.insertNth q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,A⟩ h
    obtain ⟨hu, hA⟩ := Finset.mem_sigma.mp h
    obtain ⟨hm, hi⟩ := mem_finiteTuples.mp hA
    refine mem_finiteTuples.mpr ⟨fun i => ?_, ?_⟩
    · refine Fin.succAboveCases j ?_ (fun i => ?_) i
      · simpa using hu
      · simpa using (Finset.mem_erase.mp (hm i)).2
    · intro v w
      refine Fin.succAboveCases j ?_ (fun v' => ?_) v <;>
        refine Fin.succAboveCases j ?_ (fun w' => ?_) w <;> intro H
      · rfl
      · exact False.elim ((Finset.ne_of_mem_erase (hm w')) (by simpa using H.symm))
      · exact False.elim ((Finset.ne_of_mem_erase (hm v')) (by simpa using H))
      · exact congrArg j.succAbove (hi (by simpa using H))
  · rintro ⟨u,A⟩ _ ⟨v,B⟩ _ he
    have huv : u = v := by simpa using congrFun he j
    subst v
    congr 1
    funext i
    simpa using congrFun he (j.succAbove i)
  · intro A hA
    obtain ⟨hm, hi⟩ := mem_finiteTuples.mp hA
    refine ⟨⟨A j, A ∘ j.succAbove⟩, Finset.mem_sigma.mpr ⟨hm j,
      mem_finiteTuples.mpr ⟨fun i => Finset.mem_erase.mpr
        ⟨fun he => j.succAbove_ne i (hi he), hm _⟩, hi.comp j.succAbove_right_injective⟩⟩, ?_⟩
    funext i
    refine Fin.succAboveCases j ?_ (fun i => ?_) i <;> simp
private theorem sum_insert_block {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    {r : ℕ} {P : Finset X} {x : X} (hx : x ∉ P) (g : (Fin (r + 1) → X) → R) :
    ∑ A ∈ finiteTuples (r + 1) (insert x P), g A =
      (∑ A ∈ finiteTuples (r + 1) P, g A) +
      ∑ j, ∑ A ∈ finiteTuples r P, g (Fin.insertNth j x A) := by
  classical
  let S := finiteTuples (r+1) (insert x P)
  have hS : S.filter (fun A => ∀ j, A j ≠ x) = finiteTuples (r+1) P := by
    ext A
    simp only [S, Finset.mem_filter, mem_finiteTuples, Finset.mem_insert]
    exact ⟨fun ⟨⟨h, hi⟩, hn⟩ => ⟨fun j => (h j).resolve_left (hn j), hi⟩,
      fun ⟨h, hi⟩ => ⟨⟨fun j => Or.inr (h j), hi⟩, fun j he => hx (he ▸ h j)⟩⟩
  have hcount (A : Fin (r+1) → X) (hA : A ∈ S) :
      (if ¬ ∀ j, A j ≠ x then g A else 0) = ∑ j, if A j = x then g A else 0 := by
    by_cases h : ∃ j, A j = x
    · obtain ⟨j, hj⟩ := h
      rw [ite_eq_left (fun hn => hn j hj), Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun l _ hl => ite_eq_right (fun he => hl ((mem_finiteTuples.mp hA).2 (he.trans hj.symm)))),
        ite_eq_left hj]
    · have h' (j : Fin (r+1)) : A j ≠ x := fun he => h ⟨j, he⟩
      simp [h']
  rw [← Finset.sum_filter_add_sum_filter_not S (fun A => ∀ j, A j ≠ x) g, hS, Finset.sum_filter]
  congr 1
  rw [Finset.sum_congr rfl hcount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_tuple_pivot (insert x P) j, Finset.sum_eq_single_of_mem x (Finset.mem_insert_self _ _)]
  · simp [hx]
  · intro u _ hu
    simp [hu]
private theorem sum_offDiag_rows {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    (P : Finset X) (f : X → X → R) :
    ∑ p ∈ P.offDiag, f p.1 p.2 = ∑ x ∈ P, ∑ y ∈ P.erase x, f x y := by
  classical
  have hP : P.offDiag = (P.product P).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [Finset.mem_offDiag, and_assoc]
  rw [hP, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ y ∈ P, if x ≠ y then f x y else 0) = _
  rw [← Finset.sum_filter, show P.filter (fun y => x ≠ y) = P.erase x by ext y; simp [ne_comm, and_comm]]
private theorem sum_offDiag_flip {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    (P : Finset X) (f : X → X → R) :
    ∑ p ∈ P.offDiag, f p.1 p.2 = ∑ p ∈ P.offDiag, f p.2 p.1 := by
  classical
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    ?_ ?_ (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)
  all_goals
    rintro ⟨x,y⟩ h
    simpa only [Finset.mem_offDiag, Prod.swap_prod_mk] using
      (show y ∈ P ∧ x ∈ P ∧ y ≠ x from
        ⟨(Finset.mem_offDiag.mp h).2.1, (Finset.mem_offDiag.mp h).1,
          Ne.symm (Finset.mem_offDiag.mp h).2.2⟩)
private theorem finiteTuples_erase {X : Type*} [DecidableEq X] {r : ℕ} (P : Finset X) (u : X) :
    finiteTuples r (P.erase u) =
      (finiteTuples r P).filter (fun A => ∀ j, A j ≠ u) := by
  classical
  ext A
  simp only [Finset.mem_filter, mem_finiteTuples, Finset.mem_erase, forall_and]
  tauto
private theorem sum_exterior_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (f : (Fin r → X) → X → R) :
    (∑ V ∈ P, ∑ A ∈ finiteTuples r (P.erase V), f A V) =
      ∑ A ∈ finiteTuples r P, ∑ V ∈ P.filter (fun V => ∀ j, A j ≠ V), f A V := by
  classical
  simp_rw [finiteTuples_erase, Finset.sum_filter]
  exact Finset.sum_comm
private theorem sum_cross_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (j : Fin (r + 1)) (f : (Fin (r + 1) → X) → R) :
    (∑ A ∈ finiteTuples r P, ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), f (j.insertNth V A)) =
      ∑ C ∈ finiteTuples (r + 1) P, f C := by
  rw [← sum_exterior_reindex P, ← sum_tuple_pivot]
private theorem sum_growth_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (f : Fin (r + 1) → (Fin (r + 1) → X) → X → R) :
    (∑ p ∈ P.offDiag, ∑ j, ∑ A ∈ finiteTuples r ((P.erase p.1).erase p.2), f j (j.insertNth p.1 A) p.2) =
      ∑ j, ∑ A ∈ finiteTuples (r + 1) P, ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), f j A V := by
  classical
  rw [sum_offDiag_flip P (fun U V => ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V),
      f j (j.insertNth U A) V),
    sum_offDiag_rows P (fun V U => ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V),
      f j (j.insertNth U A) V)]
  have hswap (V : X) :
      (∑ U ∈ P.erase V, ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V), f j (j.insertNth U A) V) =
      ∑ j, ∑ U ∈ P.erase V, ∑ A ∈ finiteTuples r ((P.erase U).erase V), f j (j.insertNth U A) V :=
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_exterior_reindex]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [sum_tuple_pivot (P.erase V) j]
  exact Finset.sum_congr rfl fun U _ => by rw [Finset.erase_right_comm]
private theorem half_sum_chords {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    (1 / 2 : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  classical
  have he (i : Fin n) : (∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    rw [show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by ext j; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  have hre : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr Iff.rfl (hs j i) rfl
  simp_rw [he, Finset.sum_add_distrib, hre]
  ring
private theorem both_blocks_sum {X : Type*} [DecidableEq X] {r : ℕ} (P : Finset X)
    (x y : X) (g : (Fin r → X) → ℝ) :
    (∑ A ∈ finiteTuples r P, g A) =
      (∑ A ∈ finiteTuples r (P.erase x), g A) + (∑ A ∈ finiteTuples r (P.erase y), g A) -
      (∑ A ∈ finiteTuples r ((P.erase x).erase y), g A) +
      ∑ A ∈ finiteTuples r P, if x ∈ Set.range A ∧ y ∈ Set.range A then g A else 0 := by
  classical
  simp only [finiteTuples_erase, Finset.filter_filter, Finset.sum_filter]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hx : (∀ j, A j ≠ x) ↔ x ∉ Set.range A := by simp [Set.mem_range]
  have hy : (∀ j, A j ≠ y) ↔ y ∉ Set.range A := by simp [Set.mem_range]
  simp only [hx, hy]
  by_cases hx' : x ∈ Set.range A <;> by_cases hy' : y ∈ Set.range A <;> simp [hx', hy']
private theorem chord_sum_reindex {X : Type*} [DecidableEq X] {r : ℕ}
    (P : Finset X) (A : Fin r → X) (hA : A ∈ finiteTuples r P) (w : X → X → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, if p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A then
      w p.1 p.2 else 0) = ∑ j, ∑ l, if j < l then w (A j) (A l) else 0 := by
  classical
  obtain ⟨ha, hi⟩ := mem_finiteTuples.mp hA
  rw [← Finset.sum_filter, ← half_sum_chords _ (fun j l => hw (A j) (A l)),
    ← sum_offDiag_rows Finset.univ (fun j l => w (A j) (A l))]
  congr 1
  symm
  refine Finset.sum_bij (fun p _ => (A p.1, A p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,l⟩ hp
    obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨ha j, ha l, fun he => hne (hi he)⟩, ⟨⟨j, rfl⟩, ⟨l, rfl⟩⟩⟩
  · intro p hp q hq he
    exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hp, ⟨⟨j, rfl⟩, ⟨l, rfl⟩⟩⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨j,l⟩, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      fun he => (Finset.mem_offDiag.mp hp).2.2 (congrArg A he)⟩, rfl⟩

/-- Inserting the two split blocks in order converts the opposite-side gains into an
extra-link sum. The same-side gains change the deleted set in the exterior test. -/
private theorem finite_path_merger {r : ℕ}
    (P : Finset (Finset Site)) (hn : ∀ U ∈ P, U.Nonempty)
    (hd : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V)
    (w : Finset Site → Finset Site → ℝ) (hw : ∀ x y, w x y = w y x)
    (ha : ∀ U V, Disjoint U V → ∀ x, w x (U ∪ V) = w x U + w x V)
    (S T : Finset Site) (K : Finset Site → Site → Site → ℝ) :
    let g (A : Path (r+1)) := ∑ u ∈ S, ∑ v ∈ T, chain w {v} {u} (List.ofFn A) * K (pathUnion A) u v
    let g' (A : Path (r+2)) := ∑ u ∈ S, ∑ v ∈ T, chain w {v} {u} (List.ofFn A) * K (pathUnion A) u v
    let D (A : Path (r+1)) (V : Finset Site) := ∑ u ∈ S, ∑ v ∈ T,
      chain w {v} {u} (List.ofFn A) * (K (pathUnion A ∪ V) u v - K (pathUnion A) u v)
    let f (Q : Finset (Finset Site)) := ∑ A ∈ finiteTuples (r+1) Q, g A
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      ((r+1 : ℕ) : ℝ) * (∑ A ∈ finiteTuples (r+2) P, g' A) -
      (∑ A ∈ finiteTuples (r+1) P, g A * ∑ j, ∑ l, if j < l then w (A j) (A l) else 0) +
      ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        (∑ j, w (A j) V) * D A V := by
  classical
  intro g g' D f
  have hslot (U V : Finset Site) (hUV : Disjoint U V) (j : Fin (r+1)) (A : Path r) :
      let A₁ := j.insertNth U A
      let A₂ := j.insertNth V A
      w U V * (g (j.insertNth (U ∪ V) A) - g A₁ - g A₂) =
        (g' (j.succ.insertNth V A₁) + w U V * D A₁ V) +
        (g' (j.succ.insertNth U A₂) + w V U * D A₂ U) := by
    let B := (List.ofFn A).take j
    let C := (List.ofFn A).drop j
    have hlen : B.length = j := by simp [B, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
    have h₂ (X Y : Finset Site) :
        List.ofFn (j.succ.insertNth Y (j.insertNth X A)) = B ++ X :: Y :: C := by
      rw [ofFn_insert, ofFn_insert]
      change (B ++ X :: C).take (j.val+1) ++ Y :: (B ++ X :: C).drop (j.val+1) = _
      rw [← hlen]
      have hb : B.length ≤ B.length + 1 := Nat.le_succ _
      simp [List.take_append, List.drop_append, List.take_of_length_le hb, List.drop_eq_nil_of_le hb]
    have hR (x : Finset Site) : w (U ∪ V) x = w U x + w V x := by
      rw [hw (U ∪ V), ha U V hUV, hw x U, hw x V]
    dsimp only [g, g', D]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simpa only [B, C, h₂, ofFn_insert, path_union_insert, Finset.union_assoc, Finset.union_comm V U,
      mul_assoc] using
      chain_merge w {u} {v} U V (U∪V) B C (K (pathUnion A ∪ (U∪V)) u v)
        (K (pathUnion A ∪ U) u v) (K (pathUnion A ∪ V) u v) (hw U V) (ha U V hUV) hR
  let Q (U V : Finset Site) := (P.erase U).erase V
  let G (j : Fin (r+1)) (A : Path (r+1)) (V : Finset Site) :=
    g' (j.succ.insertNth V A) + w (A j) V * D A V
  let H (U V : Finset Site) := ∑ j, ∑ A ∈ finiteTuples r (Q U V), G j (j.insertNth U A) V
  let B (U V : Finset Site) := ∑ A ∈ finiteTuples (r+1) P,
    if U ∈ Set.range A ∧ V ∈ Set.range A then w U V * g A else 0
  have hgen (p : Finset Site × Finset Site) (hp : p ∈ P.offDiag) :
      w p.1 p.2 * (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P) =
        H p.1 p.2 + H p.2 p.1 - B p.1 p.2 := by
    obtain ⟨hU, hV, hUV⟩ := Finset.mem_offDiag.mp hp
    have hM : p.1 ∪ p.2 ∉ Q p.1 p.2 := by
      intro hu
      have hne := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
      have h := hd p.1 hU (p.1 ∪ p.2) (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hu)) hne.symm
      obtain ⟨x, hx⟩ := hn p.1 hU
      exact Finset.disjoint_left.mp h hx (Finset.mem_union_left _ hx)
    have hQ : Q p.2 p.1 = Q p.1 p.2 := Finset.erase_right_comm
    have he₁ : insert p.2 (Q p.1 p.2) = P.erase p.1 :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hUV.symm, hV⟩)
    have he₂ : insert p.1 (Q p.1 p.2) = P.erase p.2 := by
      rw [← hQ]
      exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hUV, hU⟩)
    have ht := both_blocks_sum P p.1 p.2 g
    rw [← he₁, ← he₂, sum_insert_block (x := p.2) (by simp [Q]),
      sum_insert_block (x := p.1) (by simp [Q])] at ht
    have he₃ : (insert p.2 (Q p.1 p.2)).erase p.2 = Q p.1 p.2 := by simp [Q]
    rw [he₃] at ht
    change w p.1 p.2 * (_ - ∑ A ∈ finiteTuples (r+1) P, g A) = _
    rw [ht]
    change w p.1 p.2 * ((∑ A ∈ finiteTuples (r+1) (insert _ (Q p.1 p.2)), g A) - _) = _
    rw [sum_insert_block hM]
    have hsum : (∑ j : Fin (r+1), ∑ A ∈ finiteTuples r (Q p.1 p.2),
        w p.1 p.2 * (g (j.insertNth (p.1 ∪ p.2) A) - g (j.insertNth p.1 A) -
          g (j.insertNth p.2 A))) = H p.1 p.2 + H p.2 p.1 := by
      simp only [H, hQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => ?_
      simpa only [G, Fin.insertNth_apply_same] using hslot _ _ (hd _ hU _ hV hUV) j A
    rw [← hsum]
    simp only [B, mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_zero]
    ring
  have hchord : (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, B p.1 p.2) =
      ∑ A ∈ finiteTuples (r+1) P, g A * ∑ j, ∑ l, if j < l then w (A j) (A l) else 0 := by
    unfold B
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have h (p : Finset Site × Finset Site) :
        (if p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A then w p.1 p.2 * g A else 0) =
        (if p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A then w p.1 p.2 else 0) * g A := by
      split <;> simp
    simp only [h, ← Finset.sum_mul, ← mul_assoc, chord_sum_reindex P A hA w hw]
    ring
  change (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
    (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P)) = _
  rw [Finset.sum_congr rfl hgen, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← sum_offDiag_flip P H, mul_sub, hchord]
  rw [show (1 / 2 : ℝ) * ((∑ p ∈ P.offDiag, H p.1 p.2) + ∑ p ∈ P.offDiag, H p.1 p.2) =
    ∑ p ∈ P.offDiag, H p.1 p.2 by ring]
  rw [show (∑ p ∈ P.offDiag, H p.1 p.2) = _ from sum_growth_reindex P G]
  have hcross (j : Fin (r+1)) :
      (∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        g' (j.succ.insertNth V A)) = ∑ A ∈ finiteTuples (r+2) P, g' A :=
    sum_cross_reindex P j.succ g'
  have hdom :
      (∑ j : Fin (r+1), ∑ A ∈ finiteTuples (r+1) P,
        ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V), w (A j) V * D A V) =
      ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        (∑ j, w (A j) V) * D A V := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun V _ => (Finset.sum_mul ..).symm
  simp only [G, Finset.sum_add_distrib, hcross, hdom, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring
@[expose] noncomputable def finitePhasedScore (L : ℕ) (β : ℝ≥0) (k : Wave)
    (q : ℂ →L[ℝ] ℝ) {n : ℕ} [NeZero n] (A : Path n) (U : Finset Site) : ℝ :=
  (pathWeight L A).toReal * q (phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k)

@[expose] noncomputable def finitePhasedValue (L : ℕ) (β : ℝ≥0) (k : Wave)
    (q : ℂ →L[ℝ] ℝ) (r : ℕ) (P : Finset (Finset Site)) : ℝ :=
  ∑ A ∈ finiteTuples (r+1) P, finitePhasedScore L β k q A (pathUnion A)

@[expose] noncomputable def finitePhasedFlux (L : ℕ) (β : ℝ≥0) (k : Wave)
    (q : ℂ →L[ℝ] ℝ) (r : ℕ) (P : Finset (Finset Site)) : ℝ :=
  let w (U V : Finset Site) := (mergeRate L U V).toReal
  let score {n : ℕ} [NeZero n] := @finitePhasedScore L β k q n ‹NeZero n›
  ((r+1 : ℕ) : ℝ) * finitePhasedValue L β k q (r+1) P -
    (∑ A ∈ finiteTuples (r+1) P, score A (pathUnion A) *
      ∑ j, ∑ l, if j < l then w (A j) (A l) else 0) +
    ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
      (∑ j, w (A j) V) * (score A (pathUnion A ∪ V) - score A (pathUnion A))

/-- Finite partition expansion with the actual exterior deficit, projected onto a real
component. The exterior intensity stays fixed. -/
theorem finite_phased_merger {r L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (k : Wave)
    (P : Finset (Finset Site)) (hn : ∀ A ∈ P, A.Nonempty)
    (hd : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (q : ℂ →L[ℝ] ℝ) :
    let w (U V : Finset Site) := (mergeRate L U V).toReal
    let f := finitePhasedValue L β k q r
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      finitePhasedFlux L β k q r P := by
  classical
  intro w f
  let score {n : ℕ} [NeZero n] := @finitePhasedScore L β k q n ‹NeZero n›
  unfold finitePhasedFlux finitePhasedValue
  change _ = ((r + 1 : ℕ) : ℝ) * (∑ A ∈ finiteTuples (r+2) P, score A (pathUnion A)) -
    (∑ A ∈ finiteTuples (r+1) P, score A (pathUnion A) *
      ∑ j, ∑ l, if j < l then w (A j) (A l) else 0) +
    ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
      (∑ j, w (A j) V) * (score A (pathUnion A ∪ V) - score A (pathUnion A))
  let Λ := P.biUnion id
  let S := Auxiliary47.attachCandidates L Λ
  let K (U : Finset Site) (u v : Site) :=
    q (∑' z, ∑' y, F16.latticePhase k (y-z) * (vertexDeficit L β U u z v y : ℂ))
  let g {n : ℕ} (A : Path n) (U : Finset Site) :=
    ∑ u ∈ S, ∑ v ∈ S, chain w {v} {u} (List.ofFn A) * K U u v
  have hg {n : ℕ} (A : Path (n+1)) (U : Finset Site) (hA : ∀ j, A j ⊆ Λ) :
      g A U = score A U := by
    have hz (B : Finset Site) (hB : B ⊆ Λ) (x : Site) (hx : x ∉ S) : attachWeight L B x = 0 :=
      le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg hB
        (fun a _ _ => Bridge.interaction_nonneg L (x-a))).trans_eq
        (Auxiliary47.attachWeight_zero_of_notMem L Λ x hx)) (attachWeight_nonneg L B x)
    exact (real_path_score L β A U k S S (hz _ (hA 0)) (hz _ (hA (Fin.rev 0))) q).symm
  have hm (A : Finset Site) (h : A ∈ P) : A ⊆ Λ :=
    fun x hx => Finset.mem_biUnion.mpr ⟨A, h, hx⟩
  have ga {n : ℕ} (A : Path (n+1)) (hA : A ∈ finiteTuples (n+1) P) (U : Finset Site) :
      g A U = score A U := hg A U (fun j => hm _ (mem_finiteTuples.mp hA |>.1 j))
  have hb (Q : Finset (Finset Site)) (hQ : ∀ A ∈ Q, A ⊆ Λ) :
      (∑ A ∈ finiteTuples (r+1) Q, g A (pathUnion A)) = f Q := by
    exact Finset.sum_congr rfl fun A hA => hg A _ fun j => hQ _ (mem_finiteTuples.mp hA |>.1 j)
  have hsym (A B : Finset Site) : w A B = w B A := congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L A B)
  have hadd (U V : Finset Site) (hUV : Disjoint U V) (x : Finset Site) :
      w x (U ∪ V) = w x U + w x V := by
    rw [hsym x, hsym x U, hsym x V]
    exact rate_union_left L hL hUV
  have h := finite_path_merger (r := r) P hn hd w hsym hadd S S K
  change (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
    ((∑ A ∈ finiteTuples (r+1) _, g A (pathUnion A)) -
      ∑ A ∈ finiteTuples (r+1) P, g A (pathUnion A))) = _ at h
  rw [hb P hm] at h
  have hh (p : Finset Site × Finset Site) (hp : p ∈ P.offDiag) :=
    hb (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) (fun A hA => by
      rcases Finset.mem_insert.mp hA with rfl | hA
      · obtain ⟨hu,hv,_⟩ := Finset.mem_offDiag.mp hp
        exact Finset.union_subset (hm _ hu) (hm _ hv)
      · exact hm _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)))
  rw [Finset.sum_congr rfl (fun p hp => by rw [hh p hp])] at h
  have hfold (A : Path (r+1)) (V : Finset Site) :
      (∑ u ∈ S, ∑ v ∈ S, chain w {v} {u} (List.ofFn A) *
        (K (pathUnion A ∪ V) u v - K (pathUnion A) u v)) = g A (pathUnion A ∪ V) - g A (pathUnion A) := by
    simp only [g, mul_sub, Finset.sum_sub_distrib]
  simp only [hfold] at h
  rw [h]
  congr 1
  · congr 1
    · exact congrArg (_ * ·) (Finset.sum_congr rfl fun A hA => ga A hA _)
    · exact Finset.sum_congr rfl fun A hA => congrArg (· * _) (ga A hA _)
  · exact Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun V _ => by
      rw [ga A hA _, ga A hA _]

theorem finite_phased_cutoff_derivative {V : Type*} [Fintype V] [DecidableEq V]
    {D : Finset Site} (ρ : V ≃ D) {r L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (k : Wave)
    (q : ℂ →L[ℝ] ℝ) {t : ℝ}
    (h : let f := finitePhasedValue L β k q r
      let G (P : Finset (Finset Site)) := (1 / 2 : ℝ) * ∑ p ∈ P.offDiag,
        (mergeRate L p.1 p.2).toReal * (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)
      HasDerivWithinAt (fun b => ∫ ω, f (windowPartition ρ ω) ∂percolationMeasure L b.toNNReal)
        (∫ ω, G (windowPartition ρ ω) ∂percolationMeasure L t.toNNReal) (Ici 0) t) :
    HasDerivWithinAt
      (fun b => (∫ ω, finitePhasedValue L β k q r (windowPartition ρ ω) ∂
        percolationMeasure L b.toNNReal) / (D.card : ℝ))
      ((∫ ω, finitePhasedFlux L β k q r (windowPartition ρ ω) ∂
        percolationMeasure L t.toNNReal) / (D.card : ℝ)) (Ici 0) t := by
  apply (h.congr_deriv ?_).div_const
  apply integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hP := windowPartition_ok ρ ω
  exact finite_phased_merger (r := r) hL β k _ hP.1 hP.2 q
end Auxiliary877
end Z6
