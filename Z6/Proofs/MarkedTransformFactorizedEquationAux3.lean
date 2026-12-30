module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2
import Z6.Proofs.FourierVarianceThresholds

/-!
# Marked transform factorized equation: transforms of label sets

The transform `Em` of a set of labels, its identification with the marked transform of the paper and
with the two-point function, and its symmetry under rerooting.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Finset
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

/-- The volume-biased transform of the marked test of a set of labels. -/
@[expose] noncomputable def Em (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) : ℂ :=
  volumeBiasedComplex L β (fun _ K => mt L β h J K)

theorem mt_reindex (L : ℕ) (β : ℝ≥0) {ι : Type*} [DecidableEq ι] (h : ι → UnitAddTorus (Fin 6))
    (I : Finset ι) {m : ℕ} (hc : I.card = m) :
    mt L β (fun i : Fin m => h ((I.equivFinOfCardEq hc).symm i)) Finset.univ = mt L β h I := by
  funext A
  unfold mt
  by_cases hA : A.Finite
  · simp only [hA, ↓reduceIte, Finset.card_univ, Fintype.card_fin, hc]
    congr 1
    rw [Equiv.prod_comp (I.equivFinOfCardEq hc).symm
      (fun x : {x // x ∈ I} => fourierMark (h x.1) A), Finset.prod_coe_sort I
      (fun x => fourierMark (h x) A)]
  · simp [hA]

theorem markedTransform_cons_eq (L : ℕ) (β : ℝ≥0) {k : ℕ} (c : UnitAddTorus (Fin 6))
    (g : Fin (k + 1) → UnitAddTorus (Fin 6))
    (hp : ∑ i, (Fin.cons c g : Fin (k + 2) → UnitAddTorus (Fin 6)) i = 0) :
    markedTransform L β (Fin.cons c g : Fin (k + 2) → UnitAddTorus (Fin 6)) hp =
      Em L β g Finset.univ := by
  unfold markedTransform Em
  simp only [Fin.cons_succ]
  rw [finLift_markedClusterTest]

theorem em_reroot {L : ℕ} {β : ℝ≥0} {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι)
    (hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖mt L β h J (cluster ω 0)‖ₑ
      ∂percolationMeasure L β) < ⊤) :
    volumeBiasedComplex L β (fun _ K => mt L β h J K * fourierMark (-(∑ i ∈ J, h i)) K) =
      Em L β h J :=
  reroot_mark _ (mt L β h J) (fun _ hA => mt_of_infinite L β h J hA)
    (fun A x => mt_cov L β h J A x) hint

theorem erase_zero_eq_map (n : ℕ) :
    (Finset.univ.erase (0 : Fin (n + 2))) = Finset.univ.map (Fin.succEmb (n + 1)) := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.coe_succEmb]
  constructor
  · intro hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact ⟨i, trivial, rfl⟩
  · rintro ⟨i, -, rfl⟩
    exact Fin.succ_ne_zero i

theorem markedTransform_eq_em_erase (L : ℕ) (β : ℝ≥0) (n : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) :
    markedTransform L β h hh = Em L β h (Finset.univ.erase 0) := by
  have key : mt L β (fun i : Fin (n + 1) => h i.succ) Finset.univ =
      mt L β h (Finset.univ.erase 0) := by
    funext A
    unfold mt
    by_cases hA : A.Finite
    · simp only [hA, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      rw [erase_zero_eq_map, Finset.card_map, Finset.prod_map]
      simp
    · simp [hA]
  unfold markedTransform Em
  rw [finLift_markedClusterTest, key]

theorem sub_eq_em (L : ℕ) (β : ℝ≥0) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) :
    (let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
      fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
    markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)) =
      Em L β h I := by
  dsimp only
  rw [markedTransform_cons_eq]
  unfold Em
  rw [mt_reindex]

/-- The symmetric test with all labels. -/
@[expose] noncomputable def mtAll (L : ℕ) (β : ℝ≥0) (n : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (A : Set Site) : ℂ :=
  open Classical in
  if A.Finite then (normalizedVolume L β A : ℂ) ^ n * ∏ i, fourierMark (h i) A else 0

theorem em_erase_eq_mtAll {L : ℕ} {β : ℝ≥0} {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (j : Fin (n + 2))
    (hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖mt L β h (Finset.univ.erase j) (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤) :
    Em L β h (Finset.univ.erase j) =
      volumeBiasedComplex L β (fun _ K => mtAll L β n h K) := by
  have hsum : -(∑ i ∈ Finset.univ.erase j, h i) = h j := by
    have := Finset.sum_erase_add Finset.univ h (Finset.mem_univ j)
    rw [hh] at this
    exact neg_eq_of_add_eq_zero_right this
  rw [← em_reroot h _ hint, hsum]
  congr 2
  funext _ K
  unfold mt mtAll
  by_cases hK : K.Finite
  · simp only [hK, ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp
  · simp [hK]

theorem em_erase_eq (L : ℕ) (β : ℝ≥0) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0)
    (hint : ∀ J : Finset (Fin (n + 2)), (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖mt L β h J (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤) (j : Fin (n + 2)) :
    Em L β h (Finset.univ.erase j) = Em L β h (Finset.univ.erase 0) := by
  rw [em_erase_eq_mtAll h hh j (hint _), em_erase_eq_mtAll h hh 0 (hint _)]

theorem fourierMark_of_infinite (θ : UnitAddTorus (Fin 6)) {A : Set Site} (hA : ¬A.Finite) :
    fourierMark θ A = 0 := by
  have h1 : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
  simp [fourierMark, h1]

theorem em_singleton {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (i : ι)
    (hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖mt L β h {i} (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤) :
    Em L β h {i} = ((phi L β (-(h i)) : ℝ) : ℂ) := by
  classical
  rw [← em_reroot h {i} hint, ← Auxiliary265.inner_fourierMark_self hβ (-(h i))]
  unfold clusterInner
  congr 2
  funext _ K
  rw [Finset.sum_singleton, fourierMark_torus_neg, Complex.conj_conj]
  unfold mt
  by_cases hK : K.Finite
  · simp [hK]
  · simp [hK, fourierMark_of_infinite _ hK]

end Auxiliary807
end Z6

end
