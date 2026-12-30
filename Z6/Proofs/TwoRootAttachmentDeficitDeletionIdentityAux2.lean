module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
public import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables

/-! # Two-root attachment deficit deletion identity: helper lemmas (Aux2) -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary271

open Z6.Auxiliary270
/-! ### Stage 3: the diagonal and product-loss terms as finite sums over roots -/

/-- The three root sums appearing in the triple identity. -/
noncomputable def P1d (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) (w : {x : Site // x ∉ A})
    (u v : Site) : ℝ≥0∞ :=
  ∑' C : ExteriorSet A, prb L β A w C * (restoredVolume s C.val u *
    (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))

noncomputable def P2d (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) (w : {x : Site // x ∉ A})
    (u v : Site) : ℝ≥0∞ :=
  ∑' C : ExteriorSet A, prb L β A w C * (restoredVolume p C.val v *
    (offMoment L β A s u - offMoment L β (A ∪ C.val) s u))

noncomputable def P3d (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) (w : {x : Site // x ∉ A})
    (u v : Site) : ℝ≥0∞ :=
  ∑' C : ExteriorSet A, prb L β A w C * ((offMoment L β A s u - offMoment L β (A ∪ C.val) s u) *
    (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))

theorem tsum_fsum {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    ∑' i, ∑ k ∈ s, f k i = ∑ k ∈ s, ∑' i, f k i :=
  Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem tsum_mul_fsum2 {ι : Type*} (π : ι → ℝ≥0∞) (s t : Finset Site) (a b : Site → ℝ≥0∞)
    (h : Site → Site → ι → ℝ≥0∞) :
    ∑' C, π C * ∑ y ∈ s, ∑ v ∈ t, a y * b v * h y v C =
      ∑ y ∈ s, ∑ v ∈ t, a y * b v * ∑' C, π C * h y v C := by
  simp only [Finset.mul_sum]
  rw [tsum_fsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_fsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun C => by ring

theorem ell_fin (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (C : Finset Site) :
    (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) =
      ∑ x ∈ Fs L A, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x) :=
  tsum_eq_sum (fun y hy => by simp [Fs_zero L A y hy])

theorem rv_fin (L : ℕ) (A C : Finset Site) (m : ℕ) :
    mergeRate L A (C : Set Site) * ((C : Set Site).encard : ℝ≥0∞) ^ m =
      ∑ y ∈ Fs L A, ENNReal.ofReal (attachWeight L A y) * restoredVolume m C y := by
  rw [← weighted_restoredVolume L A C m]
  exact tsum_eq_sum (fun y hy => by simp [Fs_zero L A y hy])

theorem diag_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (s p : ℕ) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
      (((C : Set Site).encard : ℝ≥0∞) ^ s * finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) C +
       ((C : Set Site).encard : ℝ≥0∞) ^ p * finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x)) C) ∂percolationMeasure L β) =
      ∑' w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
        (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
            ENNReal.ofReal (attachWeight L A v) * P1d L β A s p w u v +
         ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
            ENNReal.ofReal (attachWeight L A v) * P2d L β A s p w u v) := by
  classical
  set F : Finset Site → ℝ≥0∞ := fun D => mergeRate L A (D : Set Site) *
    (((D : Set Site).encard : ℝ≥0∞) ^ s * (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) +
     ((D : Set Site).encard : ℝ≥0∞) ^ p * (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x))) with hF
  have h1 : (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
      (((C : Set Site).encard : ℝ≥0∞) ^ s * finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) C +
       ((C : Set Site).encard : ℝ≥0∞) ^ p * finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x)) C) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift F C ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    refine tsum_congr fun C => ?_
    lift (C : Set Site) to Finset Site using hω C with B hB
    simp only [finLift_coe, hF]
    ring
  rw [h1, lintegral_weighted_cluster_sum hβ A F]
  refine tsum_congr fun w => ?_
  congr 1
  have hC : ∀ C : ExteriorSet A, F C.val =
      ∑ y ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A y) *
        ENNReal.ofReal (attachWeight L A v) * (restoredVolume s C.val y *
          (offMoment L β A p v - offMoment L β (A ∪ C.val) p v)) +
      ∑ y ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A y) *
        ENNReal.ofReal (attachWeight L A v) * (restoredVolume p C.val y *
          (offMoment L β A s v - offMoment L β (A ∪ C.val) s v)) := by
    intro C
    have e : F C.val = (mergeRate L A (C.val : Set Site) * ((C.val : Set Site).encard : ℝ≥0∞) ^ s) *
        (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ C.val) p x)) +
        (mergeRate L A (C.val : Set Site) * ((C.val : Set Site).encard : ℝ≥0∞) ^ p) *
        (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ C.val) s x)) := by
      simp only [hF]; ring
    rw [e, rv_fin, rv_fin, ell_fin, ell_fin, Finset.sum_mul_sum, Finset.sum_mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
    · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : (∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A w C.val) * F C.val) =
      ∑' C : ExteriorSet A, prb L β A w C * F C.val := rfl
  rw [hsum, tsum_congr fun C => by rw [hC C]]
  simp only [mul_add]
  rw [tsum_add, tsum_mul_fsum2 (prb L β A w) (Fs L A) (Fs L A)
      (fun y => ENNReal.ofReal (attachWeight L A y)) (fun v => ENNReal.ofReal (attachWeight L A v))
      (fun y v C => restoredVolume s C.val y *
          (offMoment L β A p v - offMoment L β (A ∪ C.val) p v)),
    tsum_mul_fsum2 (prb L β A w) (Fs L A) (Fs L A)
      (fun y => ENNReal.ofReal (attachWeight L A y)) (fun v => ENNReal.ofReal (attachWeight L A v))
      (fun y v C => restoredVolume p C.val y *
          (offMoment L β A s v - offMoment L β (A ∪ C.val) s v))]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    simp only [P2d]; ring

theorem prod_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (s p : ℕ) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C *
      finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x)) C *
      finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) C ∂percolationMeasure L β) =
      ∑' w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
        ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
            ENNReal.ofReal (attachWeight L A v) * P3d L β A s p w u v := by
  classical
  set F : Finset Site → ℝ≥0∞ := fun D =>
    (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x)) *
    (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) with hF
  have h1 : (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C *
      finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A s x - offMoment L β (A ∪ D) s x)) C *
      finLift (fun D : Finset Site =>
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A p x - offMoment L β (A ∪ D) p x)) C ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift F C ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    refine tsum_congr fun C => ?_
    lift (C : Set Site) to Finset Site using hω C with B hB
    simp only [finLift_coe, hF]
    ring
  rw [h1, lintegral_weighted_cluster_sum hβ A F]
  refine tsum_congr fun w => ?_
  congr 1
  have hC : ∀ C : ExteriorSet A, F C.val =
      ∑ y ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A y) *
        ENNReal.ofReal (attachWeight L A v) *
          ((offMoment L β A s y - offMoment L β (A ∪ C.val) s y) *
          (offMoment L β A p v - offMoment L β (A ∪ C.val) p v)) := by
    intro C
    simp only [hF]
    rw [ell_fin, ell_fin, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : (∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A w C.val) * F C.val) =
      ∑' C : ExteriorSet A, prb L β A w C * F C.val := rfl
  rw [hsum, tsum_congr fun C => by rw [hC C]]
  exact tsum_mul_fsum2 (prb L β A w) (Fs L A) (Fs L A)
      (fun y => ENNReal.ofReal (attachWeight L A y)) (fun v => ENNReal.ofReal (attachWeight L A v))
      (fun y v C => (offMoment L β A s y - offMoment L β (A ∪ C.val) s y) *
          (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))

/-! ### Stage 4: assembly -/

theorem tsum_root (L : ℕ) (A : Finset Site) (g : {x : Site // x ∉ A} → ℝ≥0∞) :
    ∑' w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) * g w =
      ∑ w ∈ (Fs L A).subtype (fun x => x ∉ A), ENNReal.ofReal (attachWeight L A w) * g w :=
  tsum_eq_sum (fun x hx => by
    have : x.1 ∉ Fs L A := fun h => hx (Finset.mem_subtype.2 h)
    simp [Fs_zero L A _ this])

theorem dsum_ne_top (L : ℕ) (A : Finset Site) (g : Site → Site → ℝ≥0∞) (hg : ∀ u v, g u v ≠ ⊤) :
    (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
      ENNReal.ofReal (attachWeight L A v) * g u v) ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun u _ => ENNReal.sum_ne_top.2 fun v _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hg u v)

theorem toReal_dsum (L : ℕ) (A : Finset Site) (g : Site → Site → ℝ≥0∞) (hg : ∀ u v, g u v ≠ ⊤) :
    (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
      ENNReal.ofReal (attachWeight L A v) * g u v).toReal =
      ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, attachWeight L A u * attachWeight L A v * (g u v).toReal := by
  have hne : ∀ u v, ENNReal.ofReal (attachWeight L A u) * ENNReal.ofReal (attachWeight L A v) *
      g u v ≠ ⊤ := fun u v =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hg u v)
  rw [ENNReal.toReal_sum (fun u _ => ENNReal.sum_ne_top.2 fun v _ => hne u v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.toReal_sum (fun v _ => hne u v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A u),
    ENNReal.toReal_ofReal (attachWeight_nonneg L A v)]

theorem dsub (s : Finset Site) (f g : Site → Site → ℝ) :
    ∑ u ∈ s, ∑ v ∈ s, f u v - ∑ u ∈ s, ∑ v ∈ s, g u v = ∑ u ∈ s, ∑ v ∈ s, (f u v - g u v) := by
  simp [Finset.sum_sub_distrib]

theorem dadd (s : Finset Site) (f g : Site → Site → ℝ) :
    ∑ u ∈ s, ∑ v ∈ s, f u v + ∑ u ∈ s, ∑ v ∈ s, g u v = ∑ u ∈ s, ∑ v ∈ s, (f u v + g u v) := by
  simp [Finset.sum_add_distrib]

theorem theta_dsum {L : ℕ} {β : ℝ≥0}
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y, 0 ≤ offDeficit L β U k l x y)
    (A : Finset Site) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (w : {x : Site // x ∉ A}) :
    (∑' C : ExteriorSet A, prb L β A w C * ENNReal.ofReal (Qf L β A s p (A ∪ C.val))) =
      ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) *
        ∑' C : ExteriorSet A, prb L β A w C *
          ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v) := by
  have hq : ∀ U : Finset Site, ENNReal.ofReal (Qf L β A s p U) =
      ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * ENNReal.ofReal (offDeficit L β U s p u v) := by
    intro U
    have hnn : ∀ u v, 0 ≤ attachWeight L A u * attachWeight L A v * offDeficit L β U s p u v :=
      fun u v => mul_nonneg (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L A v))
        (hdef U s p hs hp u v)
    unfold Qf
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ => hnn u v)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hnn u v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L A v)),
      ENNReal.ofReal_mul (attachWeight_nonneg L A u)]
  simp only [hq]
  exact tsum_mul_fsum2 (prb L β A w) (Fs L A) (Fs L A) _ _
    (fun y v C => ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p y v))

/-- The three finite forms. -/
noncomputable def DgE (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) : ℝ≥0∞ :=
  ∑' w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
    (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P1d L β A s p w u v +
     ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P2d L β A s p w u v)

noncomputable def PlE (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) : ℝ≥0∞ :=
  ∑' w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
    ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P3d L β A s p w u v

noncomputable def ThE (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
    ∑' C : ExteriorSet A, prb L β A x C * ENNReal.ofReal (Qf L β A s p (A ∪ C.val))

theorem final_real {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) (A : Finset Site)
    (hmono : ∀ (C : ExteriorSet A) (m : ℕ), 1 ≤ m → ∀ y,
      offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y,
      0 ≤ offDeficit L β U k l x y)
    (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    DgE L β A s p ≠ ⊤ ∧ PlE L β A s p ≠ ⊤ ∧
    Qf L β A s p A * (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)).toReal -
      (ThE L β A s p).toReal = (DgE L β A s p).toReal - (PlE L β A s p).toReal := by
  classical
  have tri := fun (w : {x : Site // x ∉ A}) (u v : Site) =>
    triple_identity hβ hci A hmono hdef w s p hs hp u v
  have h1 : ∀ w u v, P1d L β A s p w u v ≠ ⊤ := fun w u v => (tri w u v).1
  have h2 : ∀ w u v, P2d L β A s p w u v ≠ ⊤ := fun w u v => (tri w u v).2.1
  have h3 : ∀ w u v, P3d L β A s p w u v ≠ ⊤ := fun w u v => (tri w u v).2.2.1
  have h4 : ∀ (w : {x : Site // x ∉ A}) (u v : Site), (∑' C : ExteriorSet A, prb L β A w C *
      ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)) ≠ ⊤ :=
    fun w u v => (tri w u v).2.2.2.1
  set W := (Fs L A).subtype (fun x => x ∉ A) with hW
  have hX1 := fun w => dsum_ne_top L A (P1d L β A s p w) (h1 w)
  have hX2 := fun w => dsum_ne_top L A (P2d L β A s p w) (h2 w)
  have hX3 := fun w => dsum_ne_top L A (P3d L β A s p w) (h3 w)
  have hTh : ∀ w : {x : Site // x ∉ A}, (∑' C : ExteriorSet A, prb L β A w C *
      ENNReal.ofReal (Qf L β A s p (A ∪ C.val))) ≠ ⊤ := fun w => by
    rw [theta_dsum hdef A s p hs hp w]
    exact dsum_ne_top L A _ (h4 w)
  have hj : ∀ w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) ≠ ⊤ :=
    fun _ => ENNReal.ofReal_ne_top
  have hDg : DgE L β A s p = ∑ w ∈ W, ENNReal.ofReal (attachWeight L A w) *
      (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P1d L β A s p w u v +
       ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P2d L β A s p w u v) := tsum_root L A _
  have hPl : PlE L β A s p = ∑ w ∈ W, ENNReal.ofReal (attachWeight L A w) *
      ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P3d L β A s p w u v := tsum_root L A _
  have hThE : ThE L β A s p = ∑ w ∈ W, ENNReal.ofReal (attachWeight L A w) *
      ∑' C : ExteriorSet A, prb L β A w C * ENNReal.ofReal (Qf L β A s p (A ∪ C.val)) :=
    tsum_root L A _
  have hS : (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) =
      ∑ w ∈ W, ENNReal.ofReal (attachWeight L A w) := by
    have := tsum_root L A (fun _ => (1 : ℝ≥0∞))
    simpa only [mul_one] using this
  have hne1 : ∀ w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
      (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P1d L β A s p w u v +
       ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P2d L β A s p w u v) ≠ ⊤ := fun w =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hX1 w, hX2 w⟩)
  have hne3 : ∀ w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
      ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P3d L β A s p w u v ≠ ⊤ := fun w =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hX3 w)
  have hneT : ∀ w : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A w) *
      ∑' C : ExteriorSet A, prb L β A w C * ENNReal.ofReal (Qf L β A s p (A ∪ C.val)) ≠ ⊤ :=
    fun w => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hTh w)
  refine ⟨?_, ?_, ?_⟩
  · rw [hDg]; exact ENNReal.sum_ne_top.2 fun w _ => hne1 w
  · rw [hPl]; exact ENNReal.sum_ne_top.2 fun w _ => hne3 w
  -- the per-root identity
  have per_w : ∀ w : {x : Site // x ∉ A},
      Qf L β A s p A - (∑' C : ExteriorSet A, prb L β A w C *
        ENNReal.ofReal (Qf L β A s p (A ∪ C.val))).toReal =
      (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P1d L β A s p w u v +
       ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P2d L β A s p w u v).toReal -
      (∑ u ∈ Fs L A, ∑ v ∈ Fs L A, ENNReal.ofReal (attachWeight L A u) *
        ENNReal.ofReal (attachWeight L A v) * P3d L β A s p w u v).toReal := by
    intro w
    rw [theta_dsum hdef A s p hs hp w, toReal_dsum L A _ (h4 w),
      ENNReal.toReal_add (hX1 w) (hX2 w), toReal_dsum L A _ (h1 w), toReal_dsum L A _ (h2 w),
      toReal_dsum L A _ (h3 w)]
    unfold Qf
    rw [dsub, dadd, dsub]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have h := (tri w u v).2.2.2.2
    rw [ENNReal.toReal_add (tri w u v).1 (tri w u v).2.1] at h
    have h' : offDeficit L β A s p u v - (∑' C : ExteriorSet A, prb L β A w C *
        ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)).toReal =
      (P1d L β A s p w u v).toReal + (P2d L β A s p w u v).toReal -
        (P3d L β A s p w u v).toReal := h
    calc _ = attachWeight L A u * attachWeight L A v * (offDeficit L β A s p u v -
          (∑' C : ExteriorSet A, prb L β A w C *
            ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)).toReal) := by ring
      _ = _ := by rw [h']; ring
  rw [hDg, hPl, hThE, hS, ENNReal.toReal_sum (fun w _ => hne1 w),
    ENNReal.toReal_sum (fun w _ => hne3 w), ENNReal.toReal_sum (fun w _ => hneT w),
    ENNReal.toReal_sum (fun w _ => hj w)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A _)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm (Qf L β A s p A), ← mul_sub, ← mul_sub, per_w w]

end Auxiliary271
end Z6

end
