module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.GhostPivotalFactorialRecursion
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.TranscriptScoreMoment
public import Z6.Assembly.ShapeScoreTruncated
public import Z6.Spatial.ShapeScoreUntruncated
public import Z6.Spatial.MarkProfileDerivativeBoundsAux
public import Z6.Evolution.StoppedHistoryAvailability
public import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Evolution.StoppedReciprocalCoupling
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.ShellSeedGrowthLowerBoundAux
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.SmallSeedBiasedComparison
public import Z6.Proofs.SmallSeedStoppedLikelihoodBound
public import Z6.Proofs.SmallSeedTiltedQueryBounds
public import Z6.Proofs.GhostHittingFreeBoxLimit
public import Z6.Proofs.GhostHittingScoreDerivativeBound
public import Z6.Proofs.GhostHittingIntensityComparison
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.PairNormalizedContactMomentAux
import all Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3

/-!
# Odd-first tails on even cycles: removing one contact

Removing a contact from an even cycle leaves a path (`ctl_conn`); at the level of the shape masses
a contact of minimal rate is capped at cost `G χ λ^(-γ)` if its rate is small, and otherwise a
second contact is kept as the linear pair test (`ctl_point`, `ctl_mass`); `ctl_cycle_step` turns
this into the bound of the cycle by the path tails and the pair term.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

/-! ### Removing one contact of a cycle -/

section Comb

private theorem ctl_rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hr _ _ hbc)).trans ih

variable {v t : ℕ} (u w : Fin (t + 1) → Fin v)

theorem ctl_deg_split (e : Fin (t + 1)) (i : Fin v) :
    (Finset.univ.filter fun j => u j = i ∨ w j = i).card =
      (Finset.univ.filter fun j : Fin t => u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card +
        (if u e = i ∨ w e = i then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ e, add_comm]

theorem ctl_conn (hl : ∀ j, u j ≠ w j)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (h2 : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 2) (e : Fin (t + 1)) :
    ∀ i j, Relation.ReflTransGen (fun a b => ∃ k : Fin t,
      (u (e.succAbove k) = a ∧ w (e.succAbove k) = b) ∨
        (u (e.succAbove k) = b ∧ w (e.succAbove k) = a)) i j := by
  let R : Fin v → Fin v → Prop := fun a b => ∃ k : Fin t,
      (u (e.succAbove k) = a ∧ w (e.succAbove k) = b) ∨
        (u (e.succAbove k) = b ∧ w (e.succAbove k) = a)
  have hsymm (a b : Fin v) (h : R a b) : R b a := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.symm⟩
  have key : Relation.ReflTransGen R (u e) (w e) := by
    by_contra hne
    let C := Finset.univ.filter fun i => Relation.ReflTransGen R (u e) i
    have hmem (i : Fin v) : i ∈ C ↔ Relation.ReflTransGen R (u e) i := by
      simp [C]
    have hclos (k : Fin t) : u (e.succAbove k) ∈ C ↔ w (e.succAbove k) ∈ C := by
      rw [hmem, hmem]
      exact ⟨fun h => h.tail ⟨k, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨k, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hsum1 : ∑ i ∈ C, (Finset.univ.filter fun j : Fin t =>
        u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card =
          2 * ∑ k : Fin t, (if u (e.succAbove k) ∈ C then 1 else 0) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : u (e.succAbove k) ∈ C
      · have hk' := (hclos k).1 hk
        rw [ite_eq_left hk, ← Finset.card_filter]
        have hf : C.filter (fun i => u (e.succAbove k) = i ∨ w (e.succAbove k) = i) =
            {u (e.succAbove k), w (e.succAbove k)} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h | h⟩
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          · rintro (h | h) <;> subst h
            · exact ⟨hk, Or.inl rfl⟩
            · exact ⟨hk', Or.inr rfl⟩
        rw [hf, Finset.card_pair (hl _)]
        rfl
      · have hk' : w (e.succAbove k) ∉ C := fun h => hk ((hclos k).2 h)
        rw [ite_eq_right hk, mul_zero]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
        rintro (h | h) <;> subst h <;> contradiction
    have hsum2 : ∑ i ∈ C, (Finset.univ.filter fun j : Fin t =>
        u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card + 1 = 2 * C.card := by
      have h2C : ∑ i ∈ C, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 2 * C.card := by
        rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← h2C, Finset.sum_congr rfl fun i _ => ctl_deg_split u w e i, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter]
      have hf : C.filter (fun i => u e = i ∨ w e = i) = {u e} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, h | h⟩
          · exact h.symm
          · subst h
            exact absurd ((hmem _).1 hi) hne
        · rintro rfl
          exact ⟨(hmem _).2 Relation.ReflTransGen.refl, Or.inl rfl⟩
      rw [hf, Finset.card_singleton]
    omega
  intro i j
  have hij := conn i j
  induction hij with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.trans ?_
    obtain ⟨k, hk⟩ := hab
    rcases Fin.eq_self_or_eq_succAbove e k with rfl | ⟨k', rfl⟩
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact ctl_rtg_symm hsymm key
    · exact Relation.ReflTransGen.single ⟨k', hk⟩

end Comb

/-- The pointwise cap: a contact of minimal rate is either small (cap it) or every rate is
large (keep a second contact as the pair test). -/
private theorem ctl_point {t : ℕ} (ht : 0 < t) (W : Fin (t + 1) → ℝ≥0∞) (B1 B2 : Prop)
    (thr : ℝ≥0∞) :
    (∏ j, W j) * (if B1 ∨ B2 ∨ ∃ j, thr < W j then 1 else 0) ≤
      ∑ e : Fin (t + 1), (thr * ((∏ j : Fin t, W (e.succAbove j)) *
          (if B1 ∨ B2 ∨ ∃ j : Fin t, thr < W (e.succAbove j) then 1 else 0)) +
        (∏ j : Fin t, W (e.succAbove j)) *
          (W (e.succAbove ⟨0, ht⟩) * (if thr < W (e.succAbove ⟨0, ht⟩) then 1 else 0))) := by
  obtain ⟨e, -, he⟩ := Finset.exists_min_image Finset.univ W Finset.univ_nonempty
  refine le_trans ?_ (Finset.single_le_sum (f := fun e : Fin (t + 1) => thr * ((∏ j : Fin t, W (e.succAbove j)) *
          (if B1 ∨ B2 ∨ ∃ j : Fin t, thr < W (e.succAbove j) then 1 else 0)) +
        (∏ j : Fin t, W (e.succAbove j)) *
          (W (e.succAbove ⟨0, ht⟩) * (if thr < W (e.succAbove ⟨0, ht⟩) then 1 else 0)))
    (fun _ _ => zero_le) (Finset.mem_univ e))
  rw [Fin.prod_univ_succAbove _ e]
  by_cases hb : B1 ∨ B2 ∨ ∃ j, thr < W j
  · rw [ite_eq_left hb, mul_one]
    by_cases hw : W e ≤ thr
    · have hb' : B1 ∨ B2 ∨ ∃ j : Fin t, thr < W (e.succAbove j) := by
        rcases hb with hb | hb | ⟨j, hj⟩
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · rcases Fin.eq_self_or_eq_succAbove e j with rfl | ⟨j', rfl⟩
          · exact absurd hj (not_lt.mpr hw)
          · exact Or.inr (Or.inr ⟨j', hj⟩)
      rw [ite_eq_left hb', mul_one]
      refine le_add_right ?_
      gcongr
    · push Not at hw
      have h1 := he (e.succAbove ⟨0, ht⟩) (Finset.mem_univ _)
      rw [ite_eq_left (hw.trans_le h1), mul_one]
      refine le_add_left ?_
      rw [mul_comm]
      gcongr
  · rw [ite_eq_right hb, mul_zero]
    exact zero_le

/-! ### The cap at the level of the shape masses -/

/-- The cycle graph of the target (with `t + 1` contacts). -/
abbrev ctlCyc (v t : ℕ) (u w : Fin (t + 1) → Fin v) (odd : Fin v → Bool) : ContactGraph :=
  ⟨v, t + 1, fun j => (u j, w j), odd, false⟩

/-- The path obtained by removing contact `e`. -/
abbrev ctlPath (v t : ℕ) (u w : Fin (t + 1) → Fin v) (odd : Fin v → Bool) (e : Fin (t + 1)) :
    ContactGraph :=
  ⟨v, t, fun j => (u (e.succAbove j), w (e.succAbove j)), odd, false⟩

section Mass

variable {L : ℕ} {β : ℝ≥0} {γ : ℝ}

private noncomputable def ctlBase (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  Auxiliary1033.prob L β g A * cutoffWeight L β g γ A * ENNReal.ofReal (Auxiliary1033.marks L β g a A)

private theorem ctl_row (g : ContactGraph) (a : Fin g.n → ℕ) (f : Auxiliary1033.Test g)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Auxiliary1033.row L β γ g a f A =
      ctlBase L β γ g a A * ((∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) * f A) := by
  unfold Auxiliary1033.row Auxiliary1033.base ctlBase
  ring

private theorem ctl_mass {v t : ℕ} (ht : 0 < t) (u w : Fin (t + 1) → Fin v) (odd : Fin v → Bool)
    (r : Fin v) (a : Fin v → ℕ) (B1 B2 : (Fin v → Finset (Fin 6 → ℤ)) → Prop) (thr : ℝ≥0∞) :
    Auxiliary1033.mass L β γ (ctlCyc v t u w odd) r a
        (fun A => if B1 A ∨ B2 A ∨ ∃ j, thr < mergeRate L (A (u j)) (A (w j)) then 1 else 0) ≤
      ∑ e : Fin (t + 1), (thr * Auxiliary1033.mass L β γ (ctlPath v t u w odd e) r a
          (fun A => if B1 A ∨ B2 A ∨ ∃ j : Fin t,
            thr < mergeRate L (A (u (e.succAbove j))) (A (w (e.succAbove j))) then 1 else 0) +
        Auxiliary1033.mass L β γ (ctlPath v t u w odd e) r a
          (fun A => mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩))) *
            (if thr < mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩)))
              then 1 else 0))) := by
  unfold Auxiliary1033.mass
  dsimp only [Auxiliary1033.Shapes]
  simp_rw [← ENNReal.tsum_mul_left, ← tsum_add]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum (fun A => ?_)
  have hb (e : Fin (t + 1)) :
      ctlBase L β γ (ctlPath v t u w odd e) a A = ctlBase L β γ (ctlCyc v t u w odd) a A := rfl
  simp only [ctl_row, hb]
  generalize ctlBase L β γ (ctlCyc v t u w odd) a A = K
  have hp := ctl_point ht (fun j => mergeRate L (A (u j)) (A (w j))) (B1 A) (B2 A) thr
  calc _ = K * ((∏ j, mergeRate L (A (u j)) (A (w j))) *
          (if B1 A ∨ B2 A ∨ ∃ j, thr < mergeRate L (A (u j)) (A (w j)) then 1 else 0)) * Auxiliary1033.share (A r) 0 :=
        rfl
    _ ≤ K * (∑ e : Fin (t + 1), (thr * ((∏ j : Fin t, mergeRate L (A (u (e.succAbove j)))
          (A (w (e.succAbove j)))) * (if B1 A ∨ B2 A ∨ ∃ j : Fin t, thr < mergeRate L
            (A (u (e.succAbove j))) (A (w (e.succAbove j))) then 1 else 0)) +
        (∏ j : Fin t, mergeRate L (A (u (e.succAbove j))) (A (w (e.succAbove j)))) *
          (mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩))) *
            (if thr < mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩)))
              then 1 else 0)))) * Auxiliary1033.share (A r) 0 := by gcongr
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring

end Mass

/-! ### Real and pointwise estimates -/

private theorem ctl_zpow_le {z q x : ℝ} {k : ℤ} (hx : 1 ≤ x) (hxq : x ≤ q) (hz : x⁻¹ ≤ z)
    (hzq : z ≤ q) (hk1 : -2 ≤ k) (hk2 : k ≤ 4) : z ^ k ≤ q ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := (inv_pos.2 hx0).trans_le hz
  have hq1 : 1 ≤ q := hx.trans hxq
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact (pow_le_pow_left₀ hz0.le hzq n).trans (pow_le_pow_right₀ hq1 (by omega))
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hzi : z⁻¹ ≤ x := by
      rw [inv_le_comm₀ hz0 hx0]; exact hz
    exact (pow_le_pow_left₀ (inv_pos.2 hz0).le (hzi.trans hxq) n).trans
      (pow_le_pow_right₀ hq1 (by omega))

private theorem ctl_zpow_le' {z x : ℝ} {k : ℤ} (hx : 1 ≤ x) (hz : x⁻¹ ≤ z)
    (hk1 : -2 ≤ k) (hk2 : k ≤ 4) : z ^ k ≤ x ^ 6 * z ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := (inv_pos.2 hx0).trans_le hz
  have hxz : 1 ≤ x * z := by
    have := mul_le_mul_of_nonneg_left hz hx0.le
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have hkey : x ^ 2 ≤ x ^ 6 * z ^ 4 := by
    have : x ^ 6 * z ^ 4 = x ^ 2 * (x * z) ^ 4 := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hxz)
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    rcases le_total z 1 with h | h
    · exact (pow_le_one₀ hz0.le h).trans (hx2.trans hkey)
    · exact (pow_le_pow_right₀ h (by omega)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx))
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hzi : z⁻¹ ≤ x := by
      rw [inv_le_comm₀ hz0 hx0]; exact hz
    refine le_trans ?_ hkey
    exact (pow_le_pow_left₀ (inv_pos.2 hz0).le hzi n).trans (pow_le_pow_right₀ hx (by omega))

/-- The rate test of the pair premise. -/
noncomputable def ctlH (c thr W : ℝ≥0∞) : ℝ≥0∞ :=
  W / c * (if thr < W then 1 else 0)

theorem ctlH_mono (c thr : ℝ≥0∞) : Monotone (ctlH c thr) := by
  intro W W' h
  unfold ctlH
  gcongr
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le h) h2
  · exact zero_le
  · exact le_rfl

theorem ctl_F_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x : ℝ} (hx : 1 ≤ x) {ka kc : ℤ} (hka : -2 ≤ ka) (hka' : ka ≤ 4) (hkc : -2 ≤ kc)
    (hkc' : kc ≤ 4) (A C : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (normalizedVolume L β A ^ ka) *
        (if x⁻¹ ≤ normalizedVolume L β A then 1 else 0) *
        ENNReal.ofReal (normalizedVolume L β C ^ kc) *
        (if x⁻¹ ≤ normalizedVolume L β C then 1 else 0) *
        ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
          (ENNReal.ofReal (flowG L β * chiReal L β * x)) (mergeRate L A C) ≤
      Auxiliary1205.tail L β x 9 A C := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hGχ : 0 < flowG L β * chiReal L β := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hb')
  have hWt : mergeRate L A C ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C)
  unfold ctlH
  by_cases hW : ENNReal.ofReal (flowG L β * chiReal L β * x) < mergeRate L A C
  swap
  · rw [ite_eq_right hW]; simp
  rw [ite_eq_left hW, mul_one]
  have hY : x < Auxiliary1205.Y L β A C := by
    unfold Auxiliary1205.Y
    rw [lt_div_iff₀ hGχ, mul_comm]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hWt).mp hW
  set q := Auxiliary1205.score L β x A C with hq
  have hYq : Auxiliary1205.Y L β A C ≤ q := le_max_of_le_left (le_max_right _ _)
  have hAq : normalizedVolume L β A ≤ q := by
    rw [Auxiliary1205.normalized_finset]
    exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hCq : normalizedVolume L β C ≤ q := by
    rw [Auxiliary1205.normalized_finset]
    exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hxq : x ≤ q := hY.le.trans hYq
  have hq0 : 0 ≤ q := by linarith
  rw [Auxiliary1205.tail, ite_eq_left hxq]
  have hWY : mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) =
      ENNReal.ofReal (Auxiliary1205.Y L β A C) := by
    rw [Auxiliary1205.Y, ENNReal.ofReal_div_of_pos hGχ, ENNReal.ofReal_toReal hWt]
  rw [hWY]
  by_cases hA : x⁻¹ ≤ normalizedVolume L β A
  swap
  · rw [ite_eq_right hA]; simp
  by_cases hC : x⁻¹ ≤ normalizedVolume L β C
  swap
  · rw [ite_eq_right hC]; simp
  rw [ite_eq_left hA, ite_eq_left hC, mul_one, mul_one]
  calc _ ≤ ENNReal.ofReal (q ^ 4) * ENNReal.ofReal (q ^ 4) * ENNReal.ofReal q := by
        gcongr
        · exact ctl_zpow_le hx hxq hA hAq hka hka'
        · exact ctl_zpow_le hx hxq hC hCq hkc hkc'
    _ = ENNReal.ofReal (q ^ 9) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- The cutoff moments. -/
theorem ctl_moment {L : ℕ} {β : ℝ≥0} {x : ℝ} (hx : 1 ≤ x) {k : ℤ} (hk1 : -2 ≤ k)
    (hk2 : k ≤ 4) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ k) *
        (if x⁻¹ ≤ normalizedVolume L β A then 1 else 0)) ≤
      ENNReal.ofReal (x ^ 6) *
        volumeBiased L β (fun K => ENNReal.ofReal (normalizedVolume L β K) ^ 4) := by
  unfold volumeBiased
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  set K := cluster ω 0
  by_cases hK : K.Finite
  · simp only [finLift, dite_eq_left hK, Set.Finite.coe_toFinset]
    split_ifs with h
    · rw [mul_one, mul_left_comm]
      gcongr
      have hz0 : 0 ≤ normalizedVolume L β K :=
        ((inv_pos.2 (by linarith : (0 : ℝ) < x)).trans_le h).le
      rw [← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (ctl_zpow_le' hx h hk1 hk2)
    · simp
  · simp [finLift, dite_eq_right hK]

/-- The final absorption of the pair term. -/
theorem ctl_absorb {d G c W B γ P : ℝ} {p t v : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c) (hG : c * d ≤ G) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hp : P + ((t : ℝ) + 1) + 6 * v * γ ≤ p * γ) :
    G ^ (-(t : ℤ)) * (W / (G * (d ^ (-γ)) ^ p)) * ((d ^ (-γ)) ^ 6 * B) ^ v ≤
      W * B ^ v / c ^ (t + 1) * d ^ P := by
  have hg := (mul_pos hc hd).trans_le hG
  have hx : 0 < d ^ (-γ) := Real.rpow_pos_of_pos hd _
  calc _ = W * B ^ v * ((d ^ (-γ)) ^ (6 * v) / (d ^ (-γ)) ^ p) / G ^ (t + 1) := by
        rw [zpow_neg, zpow_natCast, mul_pow, ← pow_mul, pow_succ]
        field_simp
    _ ≤ W * B ^ v * ((d ^ (-γ)) ^ (6 * v) / (d ^ (-γ)) ^ p) / (c * d) ^ (t + 1) := by
        gcongr
    _ = W * B ^ v / c ^ (t + 1) * ((d ^ (-γ)) ^ (6 * v) / (d ^ (-γ)) ^ p / d ^ (t + 1)) := by
        rw [mul_pow]; field_simp
    _ ≤ W * B ^ v / c ^ (t + 1) * d ^ P := by
        gcongr
        rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast d,
          ← Real.rpow_sub hd, ← Real.rpow_sub hd]
        apply Real.rpow_le_rpow_of_exponent_ge hd hd1
        push_cast
        nlinarith

/-- The final summation. -/
private theorem ctl_real_sum {n : ℕ} {Gχ U x lp lpg D S : ℝ} (hGχ : 0 < Gχ) (hU : 0 < U)
    (hx : 0 ≤ x) (hxl : x * lpg = lp) (S1 C1 : Fin n → ℝ)
    (hS : S ≤ ∑ e, (Gχ * x * S1 e + Gχ * (U * (D * lp))))
    (h1 : ∀ e, S1 e / U ≤ C1 e * lpg) :
    S / (Gχ * U) ≤ (∑ e, C1 e + n * D) * lp := by
  rw [div_le_iff₀ (by positivity)]
  subst hxl
  calc S ≤ _ := hS
    _ ≤ ∑ e, (C1 e * (Gχ * x * U * lpg) + Gχ * U * D * x * lpg) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have := (div_le_iff₀ hU).1 (h1 e)
        have hm : Gχ * x * S1 e ≤ Gχ * x * (C1 e * lpg * U) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### The cycle bound from the path bounds -/

private theorem ctl_mass_mul {L : ℕ} {β : ℝ≥0} {γ : ℝ} (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (c : ℝ≥0∞) (f : Auxiliary1033.Test g) :
    Auxiliary1033.mass L β γ g r a (fun A => c * f A) = c * Auxiliary1033.mass L β γ g r a f := by
  unfold Auxiliary1033.mass Auxiliary1033.row
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun A => by ring

private theorem ctl_ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℝ≥0∞) else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.2 hp)]

theorem ctl_cycle_step {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β) {γ P D : ℝ} (hD : 0 ≤ D)
    {v t : ℕ} (ht : 0 < t) (u w : Fin (t + 1) → Fin v) (odd : Fin v → Bool) (root : Fin v)
    (a : Fin v → ℕ) (B1 B2 : (Fin v → Finset (Fin 6 → ℤ)) → Prop)
    (badc : (Fin v → Finset (Fin 6 → ℤ)) → Prop) (dc : DecidablePred badc)
    (badp : Fin (t + 1) → (Fin v → Finset (Fin 6 → ℤ)) → Prop) (dp : ∀ e, DecidablePred (badp e))
    (connp : ∀ e : Fin (t + 1), ∀ i j, Relation.ReflTransGen (fun a b => ∃ k : Fin t,
      (u (e.succAbove k) = a ∧ w (e.succAbove k) = b) ∨
        (u (e.succAbove k) = b ∧ w (e.succAbove k) = a)) i j)
    (C1 : Fin (t + 1) → ℝ)
    (hS1 : ∀ e, exposureJo L β (ctlPath v t u w odd e) root a
      (withCutoff L β (ctlPath v t u w odd e) a γ fun _ A _ _ =>
        @ite _ (badp e A) (dp e A) 1 0) ≤ C1 e * flowLambda L β ^ (P + γ))
    (hbadc : ∀ A, badc A ↔ B1 A ∨ B2 A ∨ ∃ j, ENNReal.ofReal (flowG L β * chiReal L β *
      flowLambda L β ^ (-γ)) < mergeRate L (A (u j)) (A (w j)))
    (hbadp : ∀ e A, badp e A ↔ B1 A ∨ B2 A ∨ ∃ j : Fin t, ENNReal.ofReal (flowG L β *
      chiReal L β * flowLambda L β ^ (-γ)) < mergeRate L (A (u (e.succAbove j)))
        (A (w (e.succAbove j))))
    (hS2 : ∀ e, exposureSum L β (ctlPath v t u w odd e) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
      (withCutoff L β (ctlPath v t u w odd e) a γ fun _ A _ _ =>
        ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
          (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)))
          (mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩))))) ≤
        ENNReal.ofReal (exposureUnit L β (ctlPath v t u w odd e) a * (D * flowLambda L β ^ P))) :
    exposureJo L β (ctlCyc v t u w odd) root a
      (withCutoff L β (ctlCyc v t u w odd) a γ fun _ A _ _ => @ite _ (badc A) (dc A) 1 0) ≤
      (∑ e, C1 e + ((t + 1 : ℕ) : ℝ) * D) * flowLambda L β ^ P := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb'
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hGχ : 0 < flowG L β * chiReal L β := mul_pos hg hχ
  set x := flowLambda L β ^ (-γ) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg hl.le _
  set thr := ENNReal.ofReal (flowG L β * chiReal L β * x) with hthr
  set U := exposureUnit L β (ctlPath v t u w odd 0) a with hUdef
  have hUe (e : Fin (t + 1)) : exposureUnit L β (ctlPath v t u w odd e) a = U := rfl
  have hUc : exposureUnit L β (ctlCyc v t u w odd) a = flowG L β * chiReal L β * U := by
    simp only [hUdef, exposureUnit, cycleUnitT, Bool.false_eq_true, ite_false, pow_succ]
    ring
  have hU : 0 < U := by
    simp only [hUdef, exposureUnit, cycleUnitT, Bool.false_eq_true, ite_false]
    exact mul_pos (mul_pos hχ (pow_pos hGχ _)) (zpow_pos hz _)
  -- the masses
  set Z0 := ENNReal.ofReal (zetaReal L β ^ (∑ i, a i)) with hZ0
  let f1 (e : Fin (t + 1)) : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    @ite _ (badp e A) (dp e A) 1 0
  let f2 (e : Fin (t + 1)) : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    ctlH (ENNReal.ofReal (flowG L β * chiReal L β)) thr
      (mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩))))
  have hc := Auxiliary1033.raw_eq (g := ctlCyc v t u w odd) hβ γ root a (fun A =>
    @ite _ (badc A) (dc A) 1 0)
  have hcc : Auxiliary1033.mass L β γ (ctlCyc v t u w odd) root a (fun A => @ite _ (badc A) (dc A) 1 0) =
      Auxiliary1033.mass L β γ (ctlCyc v t u w odd) root a (fun A =>
        if B1 A ∨ B2 A ∨ ∃ j, thr < mergeRate L (A (u j)) (A (w j)) then 1 else 0) := by
    congr 1
    funext A
    exact ctl_ite_iff (hbadc A)
  have hcp (e : Fin (t + 1)) : Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (f1 e) =
      Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (fun A => if B1 A ∨ B2 A ∨ ∃ j : Fin t,
        thr < mergeRate L (A (u (e.succAbove j))) (A (w (e.succAbove j))) then 1 else 0) := by
    congr 1
    funext A
    exact ctl_ite_iff (hbadp e A)
  have hp1 (e : Fin (t + 1)) := Auxiliary1033.raw_eq (g := ctlPath v t u w odd e) hβ γ root a (f1 e)
  have hp2 (e : Fin (t + 1)) := Auxiliary1033.raw_eq (g := ctlPath v t u w odd e) hβ γ root a (f2 e)
  have hm := ctl_mass (L := L) (β := β) (γ := γ) ht u w odd root a B1 B2 thr
  have hcG : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hGχ).ne'
  have hm2 (e : Fin (t + 1)) : Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a
      (fun A => mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩))) *
        (if thr < mergeRate L (A (u (e.succAbove ⟨0, ht⟩))) (A (w (e.succAbove ⟨0, ht⟩)))
          then 1 else 0)) =
      ENNReal.ofReal (flowG L β * chiReal L β) * Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a
        (f2 e) := by
    rw [← ctl_mass_mul]
    congr 1
    funext A
    simp only [f2, ctlH]
    rw [← mul_assoc, ENNReal.mul_div_cancel hcG ENNReal.ofReal_ne_top]
  simp only [hm2, ← hcp, ← hcc] at hm
  -- finiteness of the path sums
  have hfin (e : Fin (t + 1)) : exposureSum L β (ctlPath v t u w odd e) root (Auxiliary164.joLaw _)
      (Auxiliary164.joEta _) a (withCutoff L β (ctlPath v t u w odd e) a γ fun _ A _ _ => f1 e A) < ⊤ := by
    have hle : exposureSum L β (ctlPath v t u w odd e) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
        (withCutoff L β (ctlPath v t u w odd e) a γ fun _ A _ _ => f1 e A) ≤
        exposureSum L β (ctlPath v t u w odd e) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
          (fun _ _ _ _ => 1) := by
      refine Auxiliary164.exposure_mono L β (ctlPath v t u w odd e) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
        _ _ fun η A ℓ v' => ?_
      unfold withCutoff
      refine mul_le_one' (Auxiliary1033.cut_le _ _ _ A) ?_
      simp only [f1]
      split_ifs <;> simp
    refine hle.trans_lt (Auxiliary164.raw_finite hβ (ctlPath v t u w odd e) root a (connp e) _ _
        ((ctlPath v t u w odd e).parityClass true) ?_)
    intro ω A hA
    refine ⟨fun i hi => hA.1 i ?_, fun i hi => hA.2.2 i ?_⟩ <;>
      simpa [ContactGraph.parityClass] using hi
  set S1 : Fin (t + 1) → ℝ := fun e => (exposureSum L β (ctlPath v t u w odd e) root
    (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a (withCutoff L β (ctlPath v t u w odd e) a γ
      fun _ A _ _ => f1 e A)).toReal with hS1def
  have hsum : exposureSum L β (ctlCyc v t u w odd) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
      (withCutoff L β (ctlCyc v t u w odd) a γ fun _ A _ _ =>
        @ite _ (badc A) (dc A) 1 0) ≤
      ENNReal.ofReal (∑ e, (flowG L β * chiReal L β * x * S1 e +
        flowG L β * chiReal L β * (U * (D * flowLambda L β ^ P)))) := by
    rw [hc]
    calc _ ≤ Z0 * ∑ e : Fin (t + 1), (thr * Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (f1 e) +
          ENNReal.ofReal (flowG L β * chiReal L β) *
            Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (f2 e)) := by gcongr
      _ = ∑ e : Fin (t + 1), (thr * (Z0 * Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (f1 e)) +
          ENNReal.ofReal (flowG L β * chiReal L β) *
            (Z0 * Auxiliary1033.mass L β γ (ctlPath v t u w odd e) root a (f2 e))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e : Fin (t + 1), (ENNReal.ofReal (flowG L β * chiReal L β * x) *
            ENNReal.ofReal (S1 e) + ENNReal.ofReal (flowG L β * chiReal L β) *
              ENNReal.ofReal (U * (D * flowLambda L β ^ P))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← hp1 e, ← hp2 e, hS1def]
          dsimp only
          rw [ENNReal.ofReal_toReal (hfin e).ne]
          gcongr
          exact (hS2 e).trans_eq (by rw [hUe])
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by
            have : 0 ≤ S1 e := ENNReal.toReal_nonneg
            positivity)]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [ENNReal.ofReal_add (by have : 0 ≤ S1 e := ENNReal.toReal_nonneg; positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hreal := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun e _ => by
    have : 0 ≤ S1 e := ENNReal.toReal_nonneg
    positivity) hsum
  have hJ : exposureJo L β (ctlCyc v t u w odd) root a
      (withCutoff L β (ctlCyc v t u w odd) a γ fun _ A _ _ =>
        @ite _ (badc A) (dc A) 1 0) =
      (exposureSum L β (ctlCyc v t u w odd) root (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
      (withCutoff L β (ctlCyc v t u w odd) a γ fun _ A _ _ =>
        @ite _ (badc A) (dc A) 1 0)).toReal /
        (flowG L β * chiReal L β * U) := by
    rw [← hUc]
    rfl
  rw [hJ]
  refine ctl_real_sum (lpg := flowLambda L β ^ (P + γ)) (lp := flowLambda L β ^ P) (D := D)
    hGχ hU hx0 ?_ S1 C1 hreal fun e => ?_
  · rw [hxdef, ← Real.rpow_add hl]
    congr 1
    ring
  · have := hS1 e
    rw [← hUe e]
    exact this

end Aux5Split
end Z6
