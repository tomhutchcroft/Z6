module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux2
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux3

/-! # From the labelled count to the clock-tested bridge sum -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

theorem pairsW_finite (ω : Bond → Bool) (x u y v : Site) : (pairsW ω x u y v).Finite := by
  have hsub : pairsW ω x u y v ⊆ pivotalBonds ω x y := by
    intro e he
    simp only [pairsW, Set.mem_ofPred_eq] at he
    exact he.1
  by_cases hy : y ∈ cluster ω x
  · exact (pivotalBonds_finite hy).subset hsub
  · refine Set.Finite.subset (Set.finite_empty) fun e he => ?_
    exact absurd (hsub he).2.1 hy

/-- The bridge set as a finset. -/
@[expose] def bset (ω : Bond → Bool) (x u y v : Site) : Finset Bond := (pairsW_finite ω x u y v).toFinset

/-- A bound on the codes of the bridges. -/
@[expose] def kbound (ω : Bond → Bool) (x u y v : Site) : ℕ := (bset ω x u y v).sup bnum

/-- The number of unchosen bridges between the third and fourth chosen bridges. -/
@[expose] def cnt (ω : Bond → Bool) (x u y v : Site) (E : Finset Bond) : ℕ :=
  ((bset ω x u y v).filter fun e => e ∉ E ∧
    (E.filter fun e' => bkey (kbound ω x u y v) ω x e' < bkey (kbound ω x u y v) ω x e).card = 3).card

/-- The weight of a chosen set of bridges for the clock test. -/
@[expose] def wfun (n z : ℝ) (ω : Bond → Bool) (x u y v : Site) (E : Finset Bond) : ℝ≥0∞ :=
  ENNReal.ofReal (clockTest n z (cnt ω x u y v E))

/-- The rank sum of the clock test. -/
@[expose] def sx (n z : ℝ) (q N : ℕ) : ℝ :=
  ∑ E ∈ (Finset.range N).powersetCard q,
    clockTest n z (((Finset.range N).filter fun e => e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)

theorem clockTest_nonneg {n z : ℝ} (hn : 0 < n) (hz : z ≤ n) (N : ℕ) : 0 ≤ clockTest n z N := by
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact pow_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hz)) _

theorem ofReal_sx {n z : ℝ} (hn : 0 < n) (hz : z ≤ n) (q N : ℕ) :
    ENNReal.ofReal (sx n z q N) = ∑ E ∈ (Finset.range N).powersetCard q,
      ENNReal.ofReal (clockTest n z (((Finset.range N).filter fun e =>
        e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)) := by
  unfold sx
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ => clockTest_nonneg hn hz _

/-- The clock rank sum over the bridges equals the sum over chosen bridge sets. -/
theorem sx_bridges {n z : ℝ} (hn : 0 < n) (hz : z ≤ n) {q : ℕ} (ω : Bond → Bool)
    (x u y v : Site) :
    ENNReal.ofReal (sx n z q (pairsW ω x u y v).ncard) =
      ∑' E : Finset Bond, if E.card = q ∧ (E : Set Bond) ⊆ pairsW ω x u y v then
        wfun n z ω x u y v E else 0 := by
  have hcard : (pairsW ω x u y v).ncard = (bset ω x u y v).card := by
    unfold bset
    rw [← Set.ncard_coe_finset]
    simp
  rw [hcard, ofReal_sx hn hz]
  have hk := rank_sum q (bset ω x u y v) (bkey (kbound ω x u y v) ω x)
    (bkey_injOn ω x _ fun e he => Finset.le_sup (f := bnum) he) (fun m => ENNReal.ofReal (clockTest n z m))
  rw [hk]
  rw [tsum_eq_sum (s := (bset ω x u y v).powersetCard q)]
  · refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.mem_powersetCard] at hE
    have hsub : (E : Set Bond) ⊆ pairsW ω x u y v := by
      intro e he
      have := hE.1 he
      simpa [bset] using this
    simp only [hE.2, hsub, and_self, ite_true, wfun, cnt]
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    split_ifs with hh
    · exfalso
      apply hE
      refine ⟨?_, hh.1⟩
      intro e he
      have := hh.2 he
      simpa [bset] using this
    · rfl

/-- The left side of the labelled count statement. -/
@[expose] def lhs2a (d : ℕ) (cfg : Bond → Bool) (x u y v : Site) (W : Finset Bond → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A : Auxiliary556.Tuple (d + 1), ∑' p : Fin d → Bond,
    {η : Bond → Bool | (∀ e ∈ Finset.univ.image p, η e = true) ∧
      (∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b)) ∧
      Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.before (pathUnion A) x y A}.indicator
    (fun _ => if u ∈ A 0 ∧ v ∈ A (Fin.last d) then W (Finset.univ.image p) else 0) cfg

theorem hint_eq {n z : ℝ} (hn : 0 < n) (hz : z ≤ n) {q : ℕ} (ω : Bond → Bool) (x y : Site)
    (hcount : ∀ (cfg : Bond → Bool) (x u y v : Site), (cluster cfg x).Finite →
      ∀ (W : Finset Bond → ℝ≥0∞), lhs2a q cfg x u y v W =
        ∑' E : Finset Bond, if E.card = q ∧ (E : Set Bond) ⊆ pairsW cfg x u y v then W E else 0)
    (hfin : (cluster ω x).Finite) :
    hint (fun N => ENNReal.ofReal (sx n z q N)) x y ω =
      ∑' x' : Site, ∑' y' : Site, lhs2a q ω x x' y y' (wfun n z ω x x' y y') := by
  unfold hint
  refine tsum_congr fun x' => tsum_congr fun y' => ?_
  show ENNReal.ofReal (sx n z q _) = _
  rw [sx_bridges hn hz, hcount ω x x' y y' hfin]

theorem hint_const {c : ℝ≥0∞} (f : ℕ → ℝ≥0∞) (x y : Site) (ω : Bond → Bool) :
    hint (fun N => c * f N) x y ω = c * hint f x y ω := by
  unfold hint
  simp only [ENNReal.tsum_mul_left]

theorem rowH_const (L : ℕ) (β : ℝ≥0) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) (U : Finset Site) :
    rowH L β (fun N => c * f N) U = c * rowH L β f U := by
  unfold rowH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [hint_const]
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

theorem cluster_avg_const (L : ℕ) (β : ℝ≥0) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    clusterAverage L β (finLift (rowH L β fun N => c * f N)) =
      c * clusterAverage L β (finLift (rowH L β f)) := by
  unfold clusterAverage
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω => ?_
  have : finLift (rowH L β fun N => c * f N) (cluster ω 0) =
      c * finLift (rowH L β f) (cluster ω 0) := by
    unfold finLift
    split_ifs with hf
    · exact rowH_const L β hc f _
    · simp
  rw [this, mul_div_assoc]

end
end SeedSwitch
end Auxiliary2986
end Z6
