module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux5
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.GeneratorAux
import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux

/-! # Exact merger expansion of marked cycles -/
public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

universe u

namespace Z6

namespace Auxiliary1102

private theorem collect_two_mark_splits {r : ℕ} [NeZero r] (i : Fin r) (hi : i ≠ 0)
    (C : (Fin (r + 1) → ℕ) → ℝ)
    (hrot : C (markVector [1, i.succ]) = C (markVector [0, i.castSucc])) :
    let m : Fin 2 → Fin r := ![0, i]
    (∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
      C (markVector (List.ofFn (splitPosition m j S)))) =
      ((i.val : ℝ) + 1) * C (markVector [0, i.succ]) +
      ((r : ℝ) - i.val + 1) * C (markVector [0, i.castSucc]) := by
  classical
  intro m
  let F (j : Fin r) := Finset.univ.filter (fun v => m v = j)
  let X := C (markVector [0, i.succ])
  let Y := C (markVector [0, i.castSucc])
  have hi0 : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  have hF₀ : F 0 = {0} := by ext v; fin_cases v <;> simp [F, m, hi]
  have hFᵢ : F i = {1} := by ext v; fin_cases v <;> simp [F, m, Ne.symm hi]
  have hF (j : Fin r) (hj : j ≠ 0) (hji : j ≠ i) : F j = ∅ := by
    ext v; fin_cases v <;> simp [F, m, hj.symm, hji.symm]
  have hPow (a : Fin 2) : ({a} : Finset (Fin 2)).powerset = {∅, {a}} := by
    ext B
    simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  have hpiece (j : Fin r) :
      (∑ S ∈ (F j).powerset, C (markVector (List.ofFn (splitPosition m j S)))) =
        (if j < i then X else Y) + (if j = 0 then Y else 0) + if j = i then X else 0 := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hF₀, hPow, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [splitPosition, m, hi0, Ne.symm hi, X, Y, hrot]
    · rcases eq_or_ne j i with rfl | hji
      · rw [hFᵢ, hPow, Finset.sum_insert (by simp), Finset.sum_singleton]
        simp [splitPosition, m, hi0, hi, X, Y]
      · have hj0 := Fin.pos_iff_ne_zero.mpr hj
        rw [hF j hj hji, Finset.powerset_empty, Finset.sum_singleton]
        rcases lt_or_gt_of_ne hji with hij | hij
        · simp [splitPosition, m, hj0, hj, hji, hij, hij.not_gt, X]
        · simp [splitPosition, m, hj0, hj, hji, hij, hij.not_gt, Y]
  change (∑ j : Fin r, ∑ S ∈ (F j).powerset, _) = ((i.val : ℝ) + 1) * X + _ * Y
  simp_rw [hpiece, Finset.sum_add_distrib]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (· < i)).card = i.val := by
    rw [show Finset.univ.filter (· < i) = Finset.Iio i by ext j; simp, Fin.card_Iio]
  have hcomp : (Finset.univ.filter (fun j : Fin r => ¬ j < i)).card = r - i.val := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (· < i)
    simp only [hcard, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hcard, hcomp, Nat.cast_sub i.isLt.le]
  simp
  ring

private noncomputable def rootSiteWeight (A : Finset Site) (x : Site) : ℝ≥0∞ :=
  if x ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0

private theorem rootSiteWeight_total (A : Finset Site) (h : A.Nonempty) :
    ∑' x, rootSiteWeight A x = 1 := by
  have he : rootSiteWeight A = (A : Set Site).indicator (fun _ => (A.card : ℝ≥0∞)⁻¹) := by
    funext x
    simp [rootSiteWeight, Set.indicator_apply]
  rw [he, ← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.mul_inv_cancel]
  · exact_mod_cast h.card_ne_zero
  · exact ENNReal.natCast_ne_top _

private theorem tuple_mass_reroot (L : ℕ) (β : ℝ≥0) {r : ℕ} (i j : Fin r)
    (W : (Fin r → Finset Site) → ℝ≥0∞)
    (hW : ∀ z A, W (translateTuple z A) = W A) :
    (∫⁻ ω, tupleSum (fun A => rootSiteWeight (A i) 0 * W A) ω ∂percolationMeasure L β) =
      ∫⁻ ω, tupleSum (fun A => rootSiteWeight (A j) 0 * W A) ω ∂percolationMeasure L β := by
  let t (ω : Bond → Bool) (x y : Site) := tupleSum (fun A =>
    rootSiteWeight (A i) x * rootSiteWeight (A j) y * W A) ω
  have hshift (ω : Bond → Bool) (z x y : Site) :
      t (shiftConfig z ω) (z + x) (z + y) = t ω x y := by
    apply tupleSum_translate
    intro A
    have he (k : Fin r) (v : Site) :
        rootSiteWeight (translateTuple z A k) (z + v) = rootSiteWeight (A k) v := by
      have hc : (translateTuple z A k).card = (A k).card := by simp [translateTuple, Equiv.arrowCongr_apply]
      rw [add_comm z v]
      simp only [rootSiteWeight, translateTuple_mem, hc]
    simp only [he, hW]
  have H : (∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun y => (measurable_tupleSum _).aemeasurable),
      lintegral_tsum (fun x => (measurable_tupleSum _).aemeasurable),
      ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun x => ?_
    change (∫⁻ ω, t ω 0 (-x) ∂percolationMeasure L β) =
      ∫⁻ ω, t ω x 0 ∂percolationMeasure L β
    rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp (measurable_tupleSum _)]
    exact lintegral_congr fun ω => by simpa using hshift ω (-x) x 0
  have hn (ω : Bond → Bool) (A : Fin r → Finset Site) (hA : ω ∈ tupleEvent A)
      (k : Fin r) : (A k).Nonempty := by
    obtain ⟨x, hx⟩ := hA.1 k
    exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self ω x)⟩
  have hout (ω : Bond → Bool) : (∑' y, t ω 0 y) =
      tupleSum (fun A => rootSiteWeight (A i) 0 * W A) ω := by
    unfold t tupleSum
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [indicator_of_mem hA, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
        rootSiteWeight_total _ (hn ω A hA j), mul_one]
    · simp [hA]
  have hin (ω : Bond → Bool) : (∑' x, t ω x 0) =
      tupleSum (fun A => rootSiteWeight (A j) 0 * W A) ω := by
    unfold t tupleSum
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [indicator_of_mem hA, ENNReal.tsum_mul_right,
        rootSiteWeight_total _ (hn ω A hA i), one_mul]
    · simp [hA]
  simpa only [hout, hin] using H

private noncomputable def rawCycleScore (L : ℕ) {r : ℕ}
    (a : Fin r → ℕ) (A : Fin r → Finset Site) : ℝ≥0∞ :=
  cycleWeight L (fun i => (A i : Set Site)) * ∏ i, ((A i).card : ℝ≥0∞) ^ a i

private theorem cycleSum_rotate {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {r : ℕ} [NeZero r] (a : Fin r → ℕ) (j : Fin r) :
    cycleSum L β r (a ∘ Equiv.addRight j) = cycleSum L β r a := by
  classical
  let σ := Equiv.addRight j
  let W := rawCycleScore L a
  have hW (z : Site) (A : Fin r → Finset Site) : W (translateTuple z A) = W A := by
    simp only [W, rawCycleScore, cycleWeight, translateTuple_coe, Auxiliary45.mergeRate_shift]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [translateTuple, Equiv.arrowCongr_apply]
  have hcov (A : Fin r → Finset Site) : rawCycleScore L (a ∘ σ) (A ∘ σ) = W A := by
    unfold W rawCycleScore cycleWeight
    congr 1
    · have hcomm (i : Fin r) : σ (finRotate r i) = finRotate r (σ i) := by
        simp only [finRotate_apply, σ, Equiv.coe_addRight]
        abel
      simpa only [Function.comp_apply, hcomm] using
        Equiv.prod_comp σ (fun i => mergeRate L (A i) (A (finRotate r i)))
    · exact Equiv.prod_comp σ (fun i => ((A i).card : ℝ≥0∞) ^ a i)
  have ht (A : Fin r → Finset Site) : tupleEvent (A ∘ σ) = tupleEvent A := by
    ext ω
    change ((∀ i, (A (σ i) : Set Site) ∈ clusters ω) ∧
      Function.Injective ((fun k => (A k : Set Site)) ∘ σ)) ↔
      (∀ i, (A i : Set Site) ∈ clusters ω) ∧ Function.Injective (fun i => (A i : Set Site))
    rw [σ.surjective.forall (p := fun i => (A i : Set Site) ∈ clusters ω)]
    refine and_congr_right fun _ => ⟨?_, fun h => h.comp σ.injective⟩
    intro h x y hxy
    obtain ⟨i, rfl⟩ := σ.surjective x
    obtain ⟨k, rfl⟩ := σ.surjective y
    exact congrArg σ (h hxy)
  have hroot (B : Finset Site) (w : ℝ≥0∞) :
      (if (0 : Site) ∈ B then w / B.card else 0) = rootSiteWeight B 0 * w := by
    unfold rootSiteWeight
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  rw [cycleSum_eq_tuples hβ, cycleSum_eq_tuples hβ]
  change (∫⁻ ω, tupleSum (fun A => if (0 : Site) ∈ A 0 then rawCycleScore L (a ∘ σ) A / (A 0).card
    else 0) ω ∂percolationMeasure L β) =
    ∫⁻ ω, tupleSum (fun A => if (0 : Site) ∈ A 0 then W A / (A 0).card else 0)
      ω ∂percolationMeasure L β
  simp only [hroot]
  refine (lintegral_congr fun ω => ?_).trans (tuple_mass_reroot L β (σ 0) 0 W hW)
  let e : Equiv.Perm (Fin r → Finset Site) := σ.symm.arrowCongr (Equiv.refl _)
  unfold tupleSum
  rw [← e.tsum_eq]
  refine tsum_congr fun A => ?_
  have he : e A = A ∘ σ := by funext i; simp [e, Equiv.arrowCongr_apply]
  simp only [he, ht, hcov, Function.comp_apply]

private theorem two_mark_rotation {L r : ℕ} {β : ℝ≥0} [NeZero r]
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin r) :
    (cycleSum L β (r+1) (markVector [1, i.succ])).toReal =
      (cycleSum L β (r+1) (markVector [0, i.castSucc])).toReal := by
  let σ : Equiv.Perm (Fin (r+1)) := Equiv.addRight 1
  have hσ : ([0, i.castSucc] : List (Fin (r+1))).map σ = [1, i.succ] := by
    simp only [List.map_cons, List.map_nil, σ, Equiv.coe_addRight, zero_add]
    congr 2
    apply Fin.ext
    rw [Fin.val_add]
    have hi : i.val + 1 < r + 1 := by omega
    simp [Nat.mod_eq_of_lt hi]
  have h : markVector [1, i.succ] ∘ σ = markVector [0, i.castSucc] := by
    funext j
    simp only [Function.comp_apply, markVector, ← hσ]
    exact List.count_map_of_injective _ _ σ.injective _
  have he := cycleSum_rotate hβ (markVector [1, i.succ]) 1
  rw [show Equiv.addRight (1 : Fin (r+1)) = σ from rfl, h] at he
  exact congrArg ENNReal.toReal he.symm

private theorem two_mark_mult {r : ℕ} [NeZero r] (i : Fin r) (hi : i ≠ 0) :
    let m : Fin 2 → Fin r := ![0,i]
    (∀ j, markVector (List.ofFn m) j ≤ 2) ∧ ¬ ∃ j, markVector (List.ofFn m) j = 2 := by
  intro m
  have hm : List.ofFn m = [0,i] := by simp [m, List.ofFn_succ]
  have h (j : Fin r) : markVector (List.ofFn m) j ≤ 1 := by
    rw [hm, markVector]
    exact List.nodup_iff_count_le_one.mp (by simp [Ne.symm hi]) j
  refine ⟨fun j => (h j).trans (by decide), fun ⟨j,hj⟩ => ?_⟩
  have hle := h j
  omega

private theorem three_mark_mult {r : ℕ} (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (j : Fin r) :
    markVector (List.ofFn m) j ≤ 2 := by
  by_contra! h
  rw [markVector, List.count_ofFn] at h
  have hfull : Finset.univ.filter (fun i => m i = j) = Finset.univ := by
    apply Finset.eq_univ_of_card
    refine le_antisymm (Finset.card_le_univ _) ?_
    rw [Fintype.card_fin]
    omega
  have hsubset : Finset.univ ⊆ Finset.univ.filter (fun i => m i = j) := hfull.ge
  have he : Finset.univ.image m ⊆ {j} := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    simpa using (Finset.mem_filter.mp (hsubset hi)).2
  have hle := Finset.card_le_card he
  simp only [Finset.card_singleton] at hle
  omega

private theorem general_to_pair {L r : ℕ} {β : ℝ≥0} [NeZero r]
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin r) (hi : i ≠ 0)
    (h : GeneralExpansion L β r 2 (![0,i])) :
    let a := markVector [0, i]
    (cycleSum L β r a) < ⊤ ∧
    Integrable (realRootScore (Auxiliary155.signedTerm L β a)) (percolationMeasure L β) ∧
    HasDerivWithinAt (fun b : ℝ => (cycleSum L b.toNNReal r a).toReal)
      (2 * flowG L β * chiReal L β * (cycleSum L β r a).toReal +
        ((i.val : ℝ) + 1) * (cycleSum L β (r+1) (markVector [0,i.succ])).toReal +
        ((r : ℝ) - i.val + 1) * (cycleSum L β (r+1) (markVector [0,i.castSucc])).toReal +
        ∫ ω, realRootScore (Auxiliary155.signedTerm L β a) ω ∂percolationMeasure L β) (Ici 0) β := by
  let m : Fin 2 → Fin r := ![0,i]
  have hm : List.ofFn m = [0,i] := by simp [m, List.ofFn_succ]
  have hx := collect_two_mark_splits i hi (fun a => (cycleSum L β (r+1) a).toReal) (two_mark_rotation hβ i)
  have hz := (two_mark_mult i hi).2
  change ¬ ∃ j, markVector (List.ofFn m) j = 2 at hz
  have hs :
      (∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        (cycleSum L β (r+1) (markVector (List.ofFn (splitPosition m j S)))).toReal) =
      ((i.val : ℝ) + 1) * (cycleSum L β (r+1) (markVector [0,i.succ])).toReal +
        ((r : ℝ) - i.val + 1) * (cycleSum L β (r+1) (markVector [0,i.castSucc])).toReal := hx
  change GeneralExpansion L β r 2 m at h
  unfold GeneralExpansion at h
  dsimp only at h
  rw [hs, ite_eq_right hz, hm, add_zero, ← add_assoc] at h
  exact h

end Auxiliary1102

open Auxiliary1102

/-- The finite merger calculation is exhausted to the lattice, where the attachment coefficients have
the stated means. The split sum chooses the subset of labels put on the right half at each
position. Multiplicities are counted before any equal marked rank terms are collected. -/
theorem marked_cycle_exact_merger_expansion_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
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
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
    (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (h_marked_attachment_means : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal)) :
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))) := by
  
  dsimp only
  intro L hL β hβ r _ hr
  obtain ⟨β₂, hlt, hb⟩ := exists_right_subcritical hβ
  obtain ⟨c, hc, C, hC⟩ := (h_subcritical_uniform_integrability L hL β₂ hb).1
  let tr : TruncationEstimates L β₂ :=
    { same_cluster := fun n k x ω hx => ((h_box_truncation L).1 n k x ω hx).2
      c := c
      C := max C 0
      hc := hc
      hC := le_max_right _ _
      radius := fun b hb' k => ((hC b hb').2.2 k).trans (by
        gcongr
        exact le_max_left _ _) }
  have hLaw (n : ℕ) : BoxGeneratorLaw L (Equiv.ulift.{u} : ULift.{u} (sites n) ≃ sites n) := by
    let J := Auxiliary2965.restrictedRate L (Equiv.ulift.{u} : ULift.{u} (sites n) ≃ sites n)
    intro f t ht
    have hp := h_merger_generator_deriv (ULift.{u} (sites n)) inferInstance inferInstance
      J (fun _ => NNReal.coe_nonneg _) f t ht
    simp only [← Auxiliary27.partition_eq_draft] at hp
    exact hp
  have hmean₁ := (h_moment_generator L hL β hβ).2.1
  have hmean₂ := (h_marked_attachment_means L hL β hβ).2.1
  -- Tuple conditioning and subtraction of finite exterior moments were proved directly.
  have _ := h_cluster_conditioning_indep
  have _ := h_exterior_deletion_loss_nonneg
  have h (d : ℕ) (hd : d ≤ 3) (m : Fin d → Fin r)
      (hm : ∀ j, markVector (List.ofFn m) j ≤ 2) : GeneralExpansion L β r d m :=
    marked_lattice_expansion hL hr hβ hb hlt tr hLaw hmean₁ hmean₂ m hd hm
  constructor
  · intro i hi
    obtain ⟨hf, hint, hd⟩ := general_to_pair hβ i hi
      (h 2 (by decide) ![0,i] (two_mark_mult i hi).1)
    refine ⟨hf, ?_, ?_⟩
    · unfold realRootScore at hint
      simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using hint
    · simpa only [realRootScore, Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal, rootBracketReal] using hd
  · intro m hm
    have ht := h 3 (by decide) m (three_mark_mult m hm)
    unfold GeneralExpansion at ht
    obtain ⟨hf, hint, hd⟩ := ht
    refine ⟨hf, ?_, ?_⟩
    · unfold realRootScore at hint
      simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using hint
    · have hs :
          (∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            (cycleSum L β (r+1) (markVector (List.ofFn (splitPosition m j S)))).toReal) =
          ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            (cycleSum L β (r+1) (markVector (List.ofFn fun v =>
              if m v < j then (m v).castSucc else if j < m v then (m v).succ
              else if v ∈ S then j.succ else j.castSucc))).toReal := by
        unfold splitPosition
        rfl
      rw [hs] at hd
      simpa only [realRootScore, Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal, rootBracketReal,
        Nat.cast_ofNat] using hd

end Z6
