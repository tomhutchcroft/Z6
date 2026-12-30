module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
import Z6.Foundations.TwoPoint
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.RootedLaw
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables

/-! # The pair-energy tree bound -/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary467

variable (L : ℕ) (β : ℝ≥0) (b : (Fin 6 → ℤ) → ℝ≥0∞)

theorem conv_eq (f g : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem tsum_sub_right (c : Fin 6 → ℤ) :
    ∑' y, twoPoint L β (y - c) = susceptibility L β := by
  rw [← tsum_twoPoint]
  exact (Equiv.subRight c).tsum_eq (fun z => twoPoint L β z)

theorem tsum_five {X : Type*} (F : X → X → X → X → X → ℝ≥0∞) :
    ∑' y, ∑' x, ∑' x', ∑' a, ∑' c, F y x x' a c =
      ∑' a, ∑' c, ∑' y, ∑' x, ∑' x', F y x x' a c := by
  calc ∑' y, ∑' x, ∑' x', ∑' a, ∑' c, F y x x' a c
      = ∑' y, ∑' x, ∑' a, ∑' x', ∑' c, F y x x' a c :=
        tsum_congr fun y => tsum_congr fun x => tsum_comm
    _ = ∑' y, ∑' a, ∑' x, ∑' x', ∑' c, F y x x' a c := tsum_congr fun y => tsum_comm
    _ = ∑' a, ∑' y, ∑' x, ∑' x', ∑' c, F y x x' a c := tsum_comm
    _ = ∑' a, ∑' y, ∑' x, ∑' c, ∑' x', F y x x' a c :=
        tsum_congr fun a => tsum_congr fun y => tsum_congr fun x => tsum_comm
    _ = ∑' a, ∑' y, ∑' c, ∑' x, ∑' x', F y x x' a c :=
        tsum_congr fun a => tsum_congr fun y => tsum_comm
    _ = ∑' a, ∑' c, ∑' y, ∑' x, ∑' x', F y x x' a c := tsum_congr fun a => tsum_comm

/-- The half-contracted kernel `q = b * τ`. -/
noncomputable def q (u : Fin 6 → ℤ) : ℝ≥0∞ := ∑' y, b y * twoPoint L β (u - y)

theorem q_inner (x c : Fin 6 → ℤ) :
    ∑' x', b (x' - x) * twoPoint L β (c - x') = q L β b (c - x) := by
  rw [q]
  refine Eq.trans (tsum_congr fun x' => ?_)
    ((Equiv.subRight x).tsum_eq fun y => b y * twoPoint L β (c - x - y))
  simp only [Equiv.subRight_apply]
  rw [show c - x - (x' - x) = c - x' by abel]

theorem q_neg (hb : ∀ z, b (-z) = b z) (u : Fin 6 → ℤ) : q L β b (-u) = q L β b u := by
  calc q L β b (-u) = ∑' y, b y * twoPoint L β (-u - y) := rfl
    _ = ∑' y, b (-y) * twoPoint L β (-u - -y) :=
        ((Equiv.neg _).tsum_eq (fun y => b y * twoPoint L β (-u - y))).symm
    _ = q L β b u := tsum_congr fun y => by
        rw [hb, show -u - -y = -(u - y) by abel, twoPoint_neg]

theorem t_eq (z : Fin 6 → ℤ) :
    contractedPairKernel L β b z = ∑' u, q L β b u * twoPoint L β (z - u) := by
  unfold contractedPairKernel
  rw [conv_eq]
  have h1 : ∀ y, b y * (twoPoint L β ⋆ᵣ₊ twoPoint L β) (z - y) =
      ∑' u, b y * twoPoint L β (u - y) * twoPoint L β (z - u) := by
    intro y
    rw [conv_eq, ← ENNReal.tsum_mul_left]
    refine Eq.trans (tsum_congr fun a => ?_)
      ((Equiv.subRight y).symm.tsum_eq fun u => b y * twoPoint L β (u - y) * twoPoint L β (z - u))
    simp only [Equiv.subRight_symm_apply]
    rw [show a + y - y = a by abel, show z - (a + y) = z - y - a by abel, mul_assoc]
  simp_rw [h1, q, ← ENNReal.tsum_mul_right]
  exact tsum_comm

theorem t_zero : contractedPairKernel L β b 0 = ∑' u, twoPoint L β u * q L β b u := by
  rw [t_eq]
  exact tsum_congr fun u => by rw [zero_sub, twoPoint_neg, mul_comm]

theorem t_neg (hb : ∀ z, b (-z) = b z) (z : Fin 6 → ℤ) :
    contractedPairKernel L β b (-z) = contractedPairKernel L β b z := by
  rw [t_eq, t_eq]
  calc ∑' u, q L β b u * twoPoint L β (-z - u)
      = ∑' u, q L β b (-u) * twoPoint L β (-z - -u) :=
        ((Equiv.neg _).tsum_eq (fun u => q L β b u * twoPoint L β (-z - u))).symm
    _ = _ := tsum_congr fun u => by
        rw [q_neg L β b hb, show -z - -u = -(z - u) by abel, twoPoint_neg]

theorem inner1 (a c : Fin 6 → ℤ) :
    ∑' y, ∑' x, ∑' x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - y) *
      twoPoint L β (c - a) * twoPoint L β (c - x) * twoPoint L β (c - x')) =
    twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b a *
      contractedPairKernel L β b 0 := by
  have h1 : ∀ y x x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - y) *
      twoPoint L β (c - a) * twoPoint L β (c - x) * twoPoint L β (c - x')) =
      (b y * twoPoint L β (a - y)) * ((twoPoint L β (a - 0) * twoPoint L β (c - a)) *
        (twoPoint L β (c - x) * (b (x' - x) * twoPoint L β (c - x')))) := by
    intros; ring
  simp_rw [h1]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, q_inner]
  have h2 : ∑' x, twoPoint L β (c - x) * q L β b (c - x) =
      contractedPairKernel L β b 0 := by
    rw [t_zero]
    exact (Equiv.subLeft c).tsum_eq (fun u => twoPoint L β u * q L β b u)
  rw [h2]
  rw [show ∑' y, b y * twoPoint L β (a - y) = q L β b a from rfl]
  ring

theorem inner2 (a c : Fin 6 → ℤ) :
    ∑' y, ∑' x, ∑' x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - x') *
      twoPoint L β (c - a) * twoPoint L β (c - x) * twoPoint L β (c - y)) =
    twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b c *
      contractedPairKernel L β b (a - c) := by
  have h1 : ∀ y x x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - x') *
      twoPoint L β (c - a) * twoPoint L β (c - x) * twoPoint L β (c - y)) =
      (b y * twoPoint L β (c - y)) * ((twoPoint L β (a - 0) * twoPoint L β (c - a)) *
        (twoPoint L β (c - x) * (b (x' - x) * twoPoint L β (a - x')))) := by
    intros; ring
  simp_rw [h1]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, q_inner]
  have h2 : ∑' x, twoPoint L β (c - x) * q L β b (a - x) =
      contractedPairKernel L β b (a - c) := by
    rw [t_eq]
    calc ∑' x, twoPoint L β (c - x) * q L β b (a - x)
        = ∑' x, (fun u => q L β b u * twoPoint L β (c - a + u)) (a - x) :=
          tsum_congr fun x => by
            simp only
            rw [show c - a + (a - x) = c - x by abel, mul_comm]
      _ = ∑' u, q L β b u * twoPoint L β (c - a + u) :=
          (Equiv.subLeft a).tsum_eq fun u => q L β b u * twoPoint L β (c - a + u)
      _ = _ := tsum_congr fun u => by
          rw [show c - a + u = -(a - c - u) by abel, twoPoint_neg]
  rw [h2]
  rw [show ∑' y, b y * twoPoint L β (c - y) = q L β b c from rfl]
  ring

theorem inner3 (hb : ∀ z, b (-z) = b z) (a c : Fin 6 → ℤ) :
    ∑' y, ∑' x, ∑' x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - x) *
      twoPoint L β (c - a) * twoPoint L β (c - x') * twoPoint L β (c - y)) =
    twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b c *
      contractedPairKernel L β b (a - c) := by
  have h1 : ∀ y x x', b y * b (x' - x) * (twoPoint L β (a - 0) * twoPoint L β (a - x) *
      twoPoint L β (c - a) * twoPoint L β (c - x') * twoPoint L β (c - y)) =
      (b y * twoPoint L β (c - y)) * ((twoPoint L β (a - 0) * twoPoint L β (c - a)) *
        (twoPoint L β (a - x) * (b (x' - x) * twoPoint L β (c - x')))) := by
    intros; ring
  simp_rw [h1]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, q_inner]
  have h2 : ∑' x, twoPoint L β (a - x) * q L β b (c - x) =
      contractedPairKernel L β b (a - c) := by
    rw [← t_neg L β b hb, neg_sub, t_eq]
    calc ∑' x, twoPoint L β (a - x) * q L β b (c - x)
        = ∑' x, (fun u => q L β b u * twoPoint L β (a - c + u)) (c - x) :=
          tsum_congr fun x => by
            simp only
            rw [show a - c + (c - x) = a - x by abel, mul_comm]
      _ = ∑' u, q L β b u * twoPoint L β (a - c + u) :=
          (Equiv.subLeft c).tsum_eq fun u => q L β b u * twoPoint L β (a - c + u)
      _ = _ := tsum_congr fun u => by
          rw [show a - c + u = -(c - a - u) by abel, twoPoint_neg]
  rw [h2]
  rw [show ∑' y, b y * twoPoint L β (c - y) = q L β b c from rfl]
  ring

theorem outer1 :
    ∑' a, ∑' c, twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b a *
        contractedPairKernel L β b 0 =
      susceptibility L β * contractedPairKernel L β b 0 ^ 2 := by
  have h1 : ∀ a c, twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b a *
      contractedPairKernel L β b 0 =
      (twoPoint L β (a - 0) * q L β b a * contractedPairKernel L β b 0) *
        twoPoint L β (c - a) := by
    intros; ring
  simp_rw [h1]
  simp only [ENNReal.tsum_mul_left, tsum_sub_right, sub_zero]
  rw [ENNReal.tsum_mul_right]
  rw [show ∑' a, twoPoint L β a * q L β b a * contractedPairKernel L β b 0 =
      contractedPairKernel L β b 0 * contractedPairKernel L β b 0 by
    rw [ENNReal.tsum_mul_right, ← t_zero]]
  ring

theorem outer2 (hb : ∀ z, b (-z) = b z) :
    ∑' a, ∑' c, twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b c *
        contractedPairKernel L β b (a - c) =
      ∑' z, twoPoint L β z * contractedPairKernel L β b z ^ 2 := by
  calc _ = ∑' c, ∑' a, twoPoint L β (a - 0) * twoPoint L β (c - a) * q L β b c *
        contractedPairKernel L β b (a - c) := tsum_comm
    _ = ∑' c, ∑' z, (twoPoint L β z * contractedPairKernel L β b z) *
        (q L β b c * twoPoint L β (z - c)) := by
        refine tsum_congr fun c => ?_
        refine Eq.trans ((Equiv.subLeft c).tsum_eq fun a => twoPoint L β (a - 0) *
          twoPoint L β (c - a) * q L β b c * contractedPairKernel L β b (a - c)).symm
          (tsum_congr fun z => ?_)
        simp only [Equiv.subLeft_apply]
        rw [sub_zero, sub_sub_cancel, show c - z - c = -z by abel, t_neg L β b hb,
          Auxiliary13.twoPoint_sub_comm L β z c]
        ring
    _ = ∑' z, ∑' c, (twoPoint L β z * contractedPairKernel L β b z) *
        (q L β b c * twoPoint L β (z - c)) := tsum_comm
    _ = _ := by
        refine tsum_congr fun z => ?_
        rw [ENNReal.tsum_mul_left, ← t_eq]
        ring

theorem tri_sum (hb : ∀ z, b (-z) = b z) :
    ∑' y, ∑' x, ∑' x', b y * b (x' - x) *
      ∑' a, ∑' c,
        (twoPoint L β (a - 0) * twoPoint L β (a - y) * twoPoint L β (c - a) *
            twoPoint L β (c - x) * twoPoint L β (c - x') +
          twoPoint L β (a - 0) * twoPoint L β (a - x') * twoPoint L β (c - a) *
            twoPoint L β (c - x) * twoPoint L β (c - y) +
          twoPoint L β (a - 0) * twoPoint L β (a - x) * twoPoint L β (c - a) *
            twoPoint L β (c - x') * twoPoint L β (c - y)) =
      susceptibility L β * contractedPairKernel L β b 0 ^ 2 +
        2 * ∑' z, twoPoint L β z * contractedPairKernel L β b z ^ 2 := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_five]
  simp only [mul_add, tsum_add]
  simp_rw [inner1 L β b, inner2 L β b, inner3 L β b hb]
  rw [outer1, outer2 L β b hb, ENNReal.tsum_mul_left, two_mul, add_assoc]

/-- The rooted energy functional `F(A, w) = (∑_y b(y - w)) E_b(A)` on finite sets. -/
noncomputable def Fset (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) : ℝ≥0∞ :=
  open Classical in
  if h : p.1.Finite then (∑ y ∈ h.toFinset, b (y - p.2)) * pairEnergy b h.toFinset else 0

theorem Fset_coe (B : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    Fset b ((B : Set (Fin 6 → ℤ)), w) = (∑ y ∈ B, b (y - w)) * pairEnergy b B := by
  classical
  simp [Fset]

theorem finLift_eq :
    finLift (fun A => pairEnergy b A ^ 2) =
      fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞)⁻¹ * ∑' w : A, Fset b (A, w) := by
  funext A
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    rw [finLift_coe, Finset.tsum_subtype' B (fun w => Fset b ((B : Set (Fin 6 → ℤ)), w))]
    simp only [Fset_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← Finset.sum_mul]
    have h := F17.card_mul_pairEnergy b B
    by_cases h0 : B.card = 0
    · simp [Finset.card_eq_zero.mp h0, pairEnergy, pairEnergySum]
    · have hc : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
      have hp : pairEnergySum b B = ∑ x ∈ B, ∑ y ∈ B, b (y - x) := rfl
      rw [← hp, ← h, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _),
        one_mul, sq]
  · simp [finLift, hA, Set.Infinite.encard_eq hA]

theorem Fset_inf (b : (Fin 6 → ℤ) → ℝ≥0∞) {A : Set (Fin 6 → ℤ)} (hA : ¬ A.Finite) (w : Fin 6 → ℤ) :
    Fset b (A, w) = 0 := by
  simp [Fset, hA]

theorem pairEnergy_image (B : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    pairEnergy b (B.image (· + x)) = pairEnergy b B := by
  classical
  have hinj : Function.Injective (· + x : (Fin 6 → ℤ) → (Fin 6 → ℤ)) := add_left_injective x
  unfold pairEnergy pairEnergySum
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image fun _ _ _ _ h => hinj h]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_image fun _ _ _ _ h => hinj h]
  simp only [add_sub_add_right_eq_sub]

theorem Fset_inv (A : Set (Fin 6 → ℤ)) (w x : Fin 6 → ℤ) :
    Fset b ((· + x) '' A, w + x) = Fset b (A, w) := by
  classical
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    have h : ((· + x) '' (B : Set (Fin 6 → ℤ))) = ((B.image (· + x) : Finset _) : Set _) := by
      rw [Finset.coe_image]
    rw [h, Fset_coe, Fset_coe, pairEnergy_image]
    have hinj : Function.Injective (· + x : (Fin 6 → ℤ) → (Fin 6 → ℤ)) := add_left_injective x
    rw [Finset.sum_image fun _ _ _ _ h => hinj h]
    simp only [add_sub_add_right_eq_sub]
  · have hinf : ¬ ((· + x) '' A).Finite := fun h =>
      hA ((Set.Infinite.image (add_left_injective x).injOn hA) h |>.elim)
    rw [Fset_inf b hinf, Fset_inf b hA]

theorem tsum_ite_mem (s : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' x, (if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
  rw [tsum_eq_sum (s := s) fun x hx => by simp [hx]]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem tsum_triple (B : Finset (Fin 6 → ℤ)) (c : (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' y, ∑' x, ∑' x', (if x ∈ B ∧ x' ∈ B ∧ y ∈ B then c y x x' else 0) =
      ∑ y ∈ B, ∑ x ∈ B, ∑ x' ∈ B, c y x x' := by
  have h1 : ∀ y x, ∑' x', (if x ∈ B ∧ x' ∈ B ∧ y ∈ B then c y x x' else 0) =
      if y ∈ B then (if x ∈ B then ∑ x' ∈ B, c y x x' else 0) else 0 := by
    intro y x
    by_cases hy : y ∈ B <;> by_cases hx : x ∈ B <;> simp [hy, hx, tsum_ite_mem]
  simp_rw [h1]
  have h2 : ∀ y, ∑' x, (if y ∈ B then (if x ∈ B then ∑ x' ∈ B, c y x x' else 0) else 0) =
      if y ∈ B then ∑ x ∈ B, ∑ x' ∈ B, c y x x' else 0 := by
    intro y
    by_cases hy : y ∈ B <;> simp [hy, tsum_ite_mem]
  simp_rw [h2]
  exact tsum_ite_mem B _

/-- The event that the three points are in the cluster of the origin. -/
def Ev (y x x' : Fin 6 → ℤ) : Set (Bond → Bool) :=
  {ω | x ∈ cluster ω 0 ∧ x' ∈ cluster ω 0 ∧ y ∈ cluster ω 0}

theorem measurableSet_Ev (y x x' : Fin 6 → ℤ) : MeasurableSet (Ev y x x') :=
  (measurableSet_mem_cluster x).inter
    ((measurableSet_mem_cluster x').inter (measurableSet_mem_cluster y))

theorem ae_integrand {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞) * Fset b (cluster ω 0, 0) =
        ∑' y, ∑' x, ∑' x', (Ev y x x').indicator (fun _ => b y * b (x' - x)) ω := by
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := by
    refine Set.encard_ne_top_iff.mp fun h => hω ?_
    rw [h]; rfl
  obtain ⟨B, hB⟩ := hfin.exists_finset_coe
  have hind : ∀ y x x', (Ev y x x').indicator (fun _ => b y * b (x' - x)) ω =
      if x ∈ B ∧ x' ∈ B ∧ y ∈ B then b y * b (x' - x) else 0 := by
    intro y x x'
    classical
    simp only [Set.indicator_apply, Ev, Set.mem_ofPred_eq, ← hB, Finset.mem_coe]
  simp_rw [hind]
  rw [tsum_triple, ← hB, Fset_coe]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, sub_zero]
  have h := F17.card_mul_pairEnergy b B
  rw [mul_left_comm, h, pairEnergySum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem lintegral_integrand (L : ℕ) (β : ℝ≥0) :
    ∫⁻ ω, ∑' y, ∑' x, ∑' x', (Ev y x x').indicator (fun _ => b y * b (x' - x)) ω
        ∂percolationMeasure L β =
      ∑' y, ∑' x, ∑' x', b y * b (x' - x) * percolationMeasure L β (Ev y x x') := by
  have hm : ∀ y x x', Measurable
      ((Ev y x x').indicator (fun _ => b y * b (x' - x))) :=
    fun y x x' => measurable_const.indicator (measurableSet_Ev y x x')
  rw [lintegral_tsum fun y => (Measurable.tsum fun x =>
    Measurable.tsum fun x' => hm y x x').aemeasurable]
  refine tsum_congr fun y => ?_
  rw [lintegral_tsum fun x => (Measurable.tsum fun x' => hm y x x').aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum fun x' => (hm y x x').aemeasurable]
  refine tsum_congr fun x' => ?_
  rw [lintegral_indicator_const (measurableSet_Ev y x x')]

theorem energy_numerator_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : ∀ z, b (-z) = b z) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * Fset b (cluster ω 0, 0) ∂percolationMeasure L β ≤
      susceptibility L β * contractedPairKernel L β b 0 ^ 2 +
        2 * ∑' z, twoPoint L β z * contractedPairKernel L β b z ^ 2 := by
  rw [lintegral_congr_ae (ae_integrand b hβ), lintegral_integrand]
  have hcl : ∀ ω : Bond → Bool, closeAt ∅ ω = ω := by
    intro ω; funext e; simp [closeAt]
  have h4 := (tree_graph_bounds L β ∅).2.2
  simp only [hcl] at h4
  rw [← tri_sum L β b hb]
  refine tsum_le_tsum fun y => tsum_le_tsum fun x => tsum_le_tsum fun x' => ?_
  exact mul_le_mul_right (h4 0 x x' y) _

end Auxiliary467

/-- The bound includes the constant kernel. -/
theorem entry_pair_energy_tree_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (b : (Fin 6 → ℤ) → ℝ≥0∞) (hb : ∀ z, b (-z) = b z) :
    let t := contractedPairKernel L β b
    let upper := t 0 ^ 2 + 2 / susceptibility L β * ∑' z, twoPoint L β z * t z ^ 2
    volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) ≤ upper ∧
      upper ≤ 3 * (⨆ z, t z) ^ 2 := by
  intro t upper
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hvb : volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) =
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * Auxiliary467.Fset b (cluster ω 0, 0)
        ∂percolationMeasure L β) / susceptibility L β := by
    rw [Auxiliary467.finLift_eq, ← lintegral_rootedLaw_eq_volumeBiased hβ (Auxiliary467.Fset b),
      lintegral_rootedLaw_of_invariant hβ (Auxiliary467.Fset b) fun A w x => Auxiliary467.Fset_inv b A w x]
  have hnum := Auxiliary467.energy_numerator_le b hβ hb
  have hinv : susceptibility L β * (susceptibility L β)⁻¹ = 1 := ENNReal.mul_inv_cancel hχ0 hχt
  refine ⟨?_, ?_⟩
  · rw [hvb]
    refine (ENNReal.div_le_div_right hnum _).trans (le_of_eq ?_)
    show _ = t 0 ^ 2 + 2 / susceptibility L β * ∑' z, twoPoint L β z * t z ^ 2
    simp only [div_eq_mul_inv, add_mul]
    congr 1
    · calc _ = t 0 ^ 2 * (susceptibility L β * (susceptibility L β)⁻¹) := by ring
        _ = _ := by rw [hinv, mul_one]
    · ring
  · set s := ⨆ z, t z with hs
    have hts : ∀ z, t z ≤ s := fun z => le_iSup t z
    have hW : ∑' z, twoPoint L β z * t z ^ 2 ≤ susceptibility L β * s ^ 2 := by
      calc ∑' z, twoPoint L β z * t z ^ 2 ≤ ∑' z, twoPoint L β z * s ^ 2 :=
            tsum_le_tsum fun z => mul_le_mul_right (pow_le_pow_left' (hts z) 2) _
        _ = susceptibility L β * s ^ 2 := by rw [ENNReal.tsum_mul_right, tsum_twoPoint]
    calc t 0 ^ 2 + 2 / susceptibility L β * ∑' z, twoPoint L β z * t z ^ 2
        ≤ s ^ 2 + 2 / susceptibility L β * (susceptibility L β * s ^ 2) :=
          add_le_add (pow_le_pow_left' (hts 0) 2) (mul_le_mul_right hW _)
      _ = s ^ 2 + 2 * s ^ 2 := by
          congr 1
          rw [div_eq_mul_inv]
          calc _ = 2 * s ^ 2 * ((susceptibility L β)⁻¹ * susceptibility L β) := by ring
            _ = _ := by rw [mul_comm _ (susceptibility L β), hinv, mul_one]
      _ = 3 * s ^ 2 := by ring

end Z6
