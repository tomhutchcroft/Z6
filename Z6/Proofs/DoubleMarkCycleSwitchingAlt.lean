module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.TwoSeededCycleSwitching
import all Z6.Proofs.TwoSeededCycleSwitchingAux

/-!
# Switching a cycle with both marks at the root

Sum the two-seeded decomposition over positions of the second mark on the opposite arc. The volume
ratio moves this mark to the root cluster, and Vandermonde's identity counts the cuts.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1031
open TreeWitnesses Auxiliary107 Auxiliary1017
noncomputable section

variable {r d L : ℕ} {β : ℝ≥0} {ω : Bond → Bool}

private theorem paths : Paths := fun _ _ _ _ p _ _ he => Auxiliary21.mem_edges p he

-- lets us sum over the position of the mark by Vandermonde's identity.
private theorem ways_sum (d : ℕ) {b c m : Site} (hf : ∀ x, (cluster ω x).Finite)
    (hc : c ∈ cluster ω b) (hm : m ∈ cluster ω b) :
    (∑' t : Fin (d+1), ways ω b c m t) =
      ((pivotalDist ω b c).choose d : ℝ≥0∞) := by
  let P := pivotalBonds ω b c ∩ pivotalBonds ω b m
  let Q := pivotalBonds ω c b ∩ pivotalBonds ω c m
  have hs : pivotalBonds ω c b = pivotalBonds ω b c := by
    ext e
    simp only [pivotalBonds, Set.mem_ofPred_eq, mem_cluster_comm ω c b,
      mem_cluster_comm (Function.update ω e false) c b]
  have hd : Disjoint P Q := Set.disjoint_left.mpr fun _ he he' =>
    (sides paths hf hm he.1).elim he.2.2.2 he'.2.2.2
  have hu : P ∪ Q = pivotalBonds ω b c := by
    unfold P Q
    rw [hs]
    ext e
    refine ⟨fun h => h.elim And.left And.left, fun he => ?_⟩
    by_cases h : m ∈ cluster (Function.update ω e false) b
    · have hm' : m ∈ cluster ω c := by rw [cluster_eq_of_mem hc]; exact hm
      exact Or.inr ⟨he, he.1, hm', fun h' => he.2.2 (by
        rw [← cluster_eq_of_mem h, cluster_eq_of_mem h']; exact mem_cluster_self _ _)⟩
    exact Or.inl ⟨he, he.1, hm, h⟩
  have hcount : pivotalDist ω b c = P.ncard + Q.ncard := by
    rw [← Set.ncard_union_eq hd ((pivotalBonds_finite hc).inter_of_left _)
      ((pivotalBonds_finite ((mem_cluster_comm _ _ _).mp hc)).inter_of_left _), hu]
    rfl
  rw [tsum_fintype, hcount, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  rfl

private abbrev G := Set Site → Set Site → ℝ≥0∞

private def moved (L : ℕ) (β : ℝ≥0) (g : G) : Test :=
  fun _ A H _ _ _ _ => ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H

private theorem moved_meas (L : ℕ) (β : ℝ≥0) (g : G) : meas (moved L β g) :=
  fun _ _ _ _ _ _ => measurable_const

private def unmarked (d : ℕ) (f : Test) (C : ℝ≥0∞) : Test :=
  fun ω A H v w x y => C * ((pivotalDist ω (y 0) (y 1)).choose d : ℝ≥0∞) * f ω A H v w x y

private theorem contact_sum (L d : ℕ) (f : Test) (C : ℝ≥0∞)
    (hf : ∀ x, (cluster ω x).Finite) (A : Set Site) :
    (∑' t : Fin (d+1), contactSum L (tested f (0 : Fin (0+1)) t C) ω A) =
      contactSum L (unmarked d f C) ω A := by
  unfold contactSum
  rw [tsum_comm]
  refine tsum_congr fun H => ?_
  rw [tsum_comm]
  refine tsum_congr fun v => ?_
  rw [tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  have hy := cl_at H.property.1 (y 0).property
  have hc : (y 1).val ∈ cluster ω (y 0) := hy.symm ▸ (y 1).property
  have hm : w.val ∈ cluster ω (y 0) := hy.symm ▸ w.property
  have hz (a b m : Site) : ways ω a b m (0 : Fin (0+1)) = 1 := by simp [ways]
  dsimp only [tested, choices, unmarked]
  simp only [hz, one_mul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ways_sum d hf hc hm]

private theorem volume_cancel (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {A H : Set Site} (ha : A.Finite) (hh : H.Finite) (hne : H.Nonempty) :
    (H.encard : ℝ≥0∞) * ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) =
      (A.encard : ℝ≥0∞) := by
  have h₀ : (H.encard : ℝ≥0∞) ≠ 0 :=
    ENat.toENNReal_eq_zero.not.mpr (encard_ne_zero.mpr hne)
  have ht : (H.encard : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr hh.encard_lt_top.ne
  unfold normalizedVolume
  rw [div_div_div_cancel_right₀ (Auxiliary214.zetaReal_pos' hβ).ne',
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h₀ ht),
    ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.mpr ha.encard_lt_top.ne),
    ENNReal.ofReal_toReal ht, ENNReal.mul_div_cancel h₀ ht]

variable [NeZero r]

private def rest (q : Fin r → Set Site) := ⋃ j : {j : Fin r // j ≠ 0}, q j

private theorem root_only (q : Fin r → Set Site) :
    (⋃ j : {j : Fin r // j ≤ 0}, q j.val) = q 0 := by
  ext x
  simp [Set.iUnion_subtype]

private theorem rest_eq (q : Fin r → Set Site) :
    (⋃ j : {j : Fin r // 0 < j}, q j.val) = rest q := by
  ext x
  simp [rest, Set.iUnion_subtype, Fin.pos_iff_ne_zero]

private theorem first_index (h : 0+1+(d+1) = r) (i : Fin (0+1)) : fstI h i = 0 := by
  apply Fin.ext
  rw [valL, Fin.val_zero]
  omega

private theorem rest_eq_arc (h : 0+1+(d+1) = r) (q : Fin r → Set Site) :
    rest q = ⋃ i, q (sndI h i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨j,hj⟩,hx⟩ := mem_iUnion.mp hx
    rcases casesI h j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (hj (first_index h i)).elim
    exact mem_iUnion.mpr ⟨i,hx⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hn : sndI h i ≠ 0 := by
      intro he
      have hv := valR h i
      rw [he, Fin.val_zero] at hv
      omega
    exact mem_iUnion.mpr ⟨⟨_,hn⟩,hi⟩

private theorem arc_vol (h : 0+1+(d+1) = r) (q : Family ω r) :
    (∑' t, ((q.val (sndI h t)).encard : ℝ≥0∞)) = ((rest q.val).encard : ℝ≥0∞) := by
  have hd : Pairwise (Function.onFun Disjoint (fun t => q.val (sndI h t))) := by
    intro i j hij
    refine disj (q.property.1 _) (q.property.1 _) fun he => hij ?_
    exact Sum.inr.inj ((idx h).injective (q.property.2 he))
  rw [tsum_fintype, rest_eq_arc h, Set.encard_iUnion_of_finite hd, finsum_eq_sum_of_fintype]
  exact (map_sum ENat.toENNRealRingHom (fun i => (q.val (sndI h i)).encard) Finset.univ).symm

private theorem move_mark (h : 0+1+(d+1) = r) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : ∀ x, (cluster ω x).Finite) (q : Family ω r) :
    (∑' t, ((q.val (sndI h t)).encard : ℝ≥0∞)) *
      ENNReal.ofReal (normalizedVolume L β (q.val 0) / normalizedVolume L β (rest q.val)) =
        ((q.val 0).encard : ℝ≥0∞) := by
  have hq (j) : (q.val j).Finite := by
    obtain ⟨x,hx⟩ := q.property.1 j
    exact hx ▸ hf x
  rw [arc_vol h]
  apply volume_cancel hβ (hq 0) (Set.finite_iUnion fun j : {j : Fin r // j ≠ 0} => hq j.val)
  change (rest q.val).Nonempty
  rw [rest_eq_arc h]
  obtain ⟨x,hx⟩ := q.property.1 (sndI h 0)
  exact ⟨x, mem_iUnion.mpr ⟨0, hx ▸ mem_cluster_self _ _⟩⟩

-- Resolve each edge using its two independently chosen endpoints.
omit [NeZero r] in
private theorem edge_sum (L : ℕ) (q : Fin r → Set Site) :
    (∑' (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
      ∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) = cycleWeight L q := by
  have he (u : (j : Fin r) → q j) := Auxiliary170.prod_tsum_weights
    (fun j (z : q (finRotate r j)) => ENNReal.ofReal (interaction L (z.val - (u j).val)))
  simp_rw [he]
  exact Auxiliary170.prod_tsum_weights (fun j (u : q j) =>
    ∑' z : q (finRotate r j), ENNReal.ofReal (interaction L (z.val - u.val)))

private theorem double_prod (q : Fin r → Set Site) :
    (∏ j, ((q j).encard : ℝ≥0∞) ^ markVector [0,0] j) = ((q 0).encard : ℝ≥0∞)^2 := by
  rw [Finset.prod_eq_single 0]
  · simp [markVector]
  · intro j _ hj
    simp [markVector, Ne.symm hj]
  · simp

private def summand (L : ℕ) (β : ℝ≥0) (g : G) (i : Fin r) (q : Family ω r) : ℝ≥0∞ :=
  if 0 ∈ q.val 0 then
    ((q.val 0).encard : ℝ≥0∞) * (((q.val i).encard : ℝ≥0∞) *
      (cycleWeight L q.val * (ENNReal.ofReal
        (normalizedVolume L β (q.val 0) / normalizedVolume L β (rest q.val)) *
        g (q.val 0) (rest q.val)))) / ((q.val 0).encard : ℝ≥0∞)
  else 0

private theorem original_sum (L : ℕ) (β : ℝ≥0) (g : G) (i : Fin r) :
    original L (moved L β g) ω 0 0 i = ∑' q : Family ω r, summand L β g i q := by
  unfold original
  refine tsum_congr fun q => ?_
  dsimp only [moved, summand]
  rw [root_only, rest_eq]
  split
  · simp only [ENNReal.tsum_const, ENat.card_coe_set_eq, ENNReal.tsum_mul_right, edge_sum]
  · rfl

private def forget (q : cycleTuples r ω (cluster ω 0)) : Family ω r :=
  ⟨q.val, q.property.1, q.property.2.1⟩

private theorem rooted_sum (L : ℕ) (β : ℝ≥0) (g : G) (i : Fin r) :
    (∑' q : Family ω r, summand L β g i q) =
      ∑' q : cycleTuples r ω (cluster ω 0), summand L β g i (forget q) := by
  have hi : Function.Injective (forget (r := r) (ω := ω)) :=
    fun _ _ h => Subtype.ext (congrArg (fun p : Family ω r => p.val) h)
  have hs : Function.support (summand L β g i (ω := ω)) ⊆ Set.range forget := by
    intro q hq
    have h : 0 ∈ q.val 0 := by
      by_contra hn
      exact hq (ite_eq_right hn)
    exact ⟨⟨q.val, q.property.1, q.property.2, (cl_at (q.property.1 0) h).symm⟩,rfl⟩
  exact (hi.tsum_eq hs).symm

private theorem sum_summand (h : 0+1+(d+1) = r)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : ∀ x, (cluster ω x).Finite)
    (g : G) (q : cycleTuples r ω (cluster ω 0)) :
    (∑' t, summand L β g (sndI h t) (forget q)) =
      cycleWeight L q.val * (∏ j, ((q.val j).encard : ℝ≥0∞) ^ markVector [0,0] j) *
        g (q.val 0) (rest q.val) / ((cluster ω 0).encard : ℝ≥0∞) := by
  have hq : 0 ∈ q.val 0 := by rw [q.property.2.2]; exact mem_cluster_self _ _
  have ht := move_mark h hβ hf (forget q)
  simp only [forget, div_eq_mul_inv] at ht
  simp only [summand, forget, hq, ite_true, div_eq_mul_inv, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, double_prod, sq]
  rw [← congrArg Set.encard q.property.2.2, mul_left_comm (∑' t, ((q.val (sndI h t)).encard : ℝ≥0∞)),
    ← mul_assoc (∑' t, ((q.val (sndI h t)).encard : ℝ≥0∞)), ht]
  ac_rfl

private def cycleFn (r : ℕ) [NeZero r] (L : ℕ) (g : G) (ω : Config) (K : Set Site) :=
  ∑' q : cycleTuples r ω K, cycleWeight L q.val *
    (∏ j, ((q.val j).encard : ℝ≥0∞) ^ markVector [0,0] j) * g (q.val 0) (rest q.val)

-- For an arbitrary test g, the countable closed and open sums give measurable
-- representatives on the full-measure event of finite clusters.
private theorem cycle_integral (h : 0+1+(d+1) = r)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : G) :
    rootBracket L β (cycleFn r L g) =
      ∑' t : Fin (d+1), ∫⁻ ω, original L (moved L β g) ω (fstI h (Fin.last 0))
        (fstI h 0) (sndI h t) ∂percolationMeasure L β := by
  have hm (t : Fin (d+1)) : AEMeasurable
      (fun ω => original L (moved L β g) ω (fstI h (Fin.last 0)) (fstI h 0) (sndI h t))
        (percolationMeasure L β) := by
    have hm' : Measurable (fun ω => ∑' D,
        closedTerm L (moved L β g) (0 : Fin (0+1)) t D ω) :=
      Measurable.tsum (fun D => mc (moved_meas L β g) D)
    refine hm'.aemeasurable.congr ?_
    filter_upwards [finite_ae hβ] with ω hf
    exact ((original_eq _ _ _).trans (raw_sum h hf 0 t)).symm
  rw [← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [finite_ae hβ] with ω hf
  simp only [first_index, original_sum, rooted_sum]
  rw [tsum_comm (α := ℝ≥0∞) (ι := Fin (d+1))]
  unfold cycleFn
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun q => (sum_summand h hβ hf g q).symm

private theorem contact_integral (d : ℕ) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Test) (hf : meas f) (C : ℝ≥0∞) :
    rootBracket L β (contactSum L (unmarked d f C)) =
      ∑' t : Fin (d+1), rootBracket L β (contactSum L (tested f (0 : Fin (0+1)) t C)) := by
  have hm (t : Fin (d+1)) : AEMeasurable
      (fun ω => contactSum L (tested f (0 : Fin (0+1)) t C) ω (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
    have hm' : Measurable (fun ω => C * ∑' D, openTerm L f (0 : Fin (0+1)) t D ω) :=
      measurable_const.mul (Measurable.tsum fun D => mo hf D)
    refine hm'.aemeasurable.congr ?_
    filter_upwards [finite_ae hβ] with ω hω
    exact (open_sum paths hω C).symm
  unfold rootBracket
  rw [← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [finite_ae hβ] with ω hω
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, contact_sum L d f C hω]

private theorem result (hL : 1 ≤ L) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hr : 2 ≤ r) (hs : Switch L β) (g : G) :
    rootBracket L β (cycleFn r L g) / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ *
        (rootBracket L β (contactSum L (unmarked (r-2) (moved L β g) (scale L β (r-2)))) /
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  have h : 0+1+(r-2+1) = r := by omega
  rw [cycle_integral h hβ, contact_integral _ hβ _ (moved_meas L β g)]
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  exact Auxiliary1017.collapse h hL hβ₀ hβ hr hs paths (moved_meas L β g) 0 t

end
end Auxiliary1031

set_option linter.unusedVariables false in
/-- The test sees the retained cluster and the union of all other pieces.
Positive subcritical intensity makes the switching rate and cycle unit defined. Positive tests
identify the two measures. -/
theorem double_mark_cycle_switching_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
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
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
          ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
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
          ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H) := by
  have hs : Auxiliary1017.Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hβ₀ hβ).1 R hR G hG).2
  -- The ordered contact sum is used directly. Its mass and marginal are unnecessary.
  clear h_resolved_two_contact_mass_and_marginal
  have he := Auxiliary1031.result hL hβ₀ hβ hr hs g
  dsimp only
  rw [sum_markVector, show (([0, 0] : List (Fin r)).length : ℤ) - 2 = 0 by simp,
    zpow_zero, mul_one]
  simp only [mul_assoc _ (ENNReal.ofReal _) (g _ _)]
  exact he

end Z6
