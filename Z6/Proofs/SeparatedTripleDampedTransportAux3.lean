module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Separated triples, damped transport: the source split and the excess

The source term with the trivial test is at most the sum of the three tested source terms (near
bridge, short stretch, large pieces); this needs the almost-everywhere measurability of the tested
integrands, proved here for every test whose events are measurable, in particular for the
small-middle-cut test. The excess of the near-bridge input is at most the normalization times the
nonseparated mass.
-/

@[expose] public section

open MeasureTheory Set
open Classical
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary427

/-! ### Subtype sums -/

theorem tsum_subtype_congr {α : Type*} {p q : α → Prop} (h : ∀ a, p a ↔ q a)
    (f : α → ℝ≥0∞) : ∑' x : {x // p x}, f x.1 = ∑' x : {x // q x}, f x.1 := by
  have hpq : p = q := funext fun a => propext (h a)
  subst hpq
  rfl

theorem tsum_subtype_and_ne {α : Type*} (p : α → Prop) (B : α) (f : α → ℝ≥0∞) :
    ∑' x : {x // p x ∧ x ≠ B}, f x.1 = ∑' x : {x // p x}, if x.1 = B then 0 else f x.1 := by
  refine (tsum_subtype {x | p x ∧ x ≠ B} f).trans
    (Eq.trans ?_ (tsum_subtype {x | p x} (fun x => if x = B then 0 else f x)).symm)
  refine tsum_congr fun x => ?_
  by_cases hp : p x <;> by_cases hB : x = B <;> simp [Set.indicator, hp, hB]

theorem tsum_le_three {α : Type*} {f g h k : α → ℝ≥0∞} (hf : ∀ a, f a ≤ g a + h a + k a) :
    ∑' a, f a ≤ ∑' a, g a + ∑' a, h a + ∑' a, k a := by
  calc ∑' a, f a ≤ ∑' a, (g a + h a + k a) := tsum_le_tsum hf
    _ = _ := by rw [tsum_add, tsum_add]

/-! ### The source integrand -/

/-- The cap `M₀ (1 - exp (-|A|/M₀))`. -/
noncomputable def capM (M₀ : ℝ) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))

/-- The summand of a tested source term for one singleton cluster `C`. -/
noncomputable def srcG (L : ℕ) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (ω σ : Bond → Bool) (A B C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  capM M₀ (A ∪ C) * capM M₀ B *
    ∑' u : Fin 3 → (A ∪ C : Set (Fin 6 → ℤ)), ∑' v : Fin 3 → B, ∑' s : C,
      if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C ∧
          Function.Injective (fun i => cluster ω (u i)) ∧
          Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
        (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
          ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
      else 0

/-- The tested source summand for the pair `A, B`. -/
noncomputable def srcF (L : ℕ) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (ω σ : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B},
    srcG L M₀ test ω σ A B C.1

/-- The integrand of a bracket. -/
noncomputable def brkInt
    (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (p : (Bond → Bool) × (Bond → Bool)) : ℝ≥0∞ :=
  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (fun e => p.1 e || p.2 e) ∧
      B ≠ cluster (fun e => p.1 e || p.2 e) 0},
    F p.1 (fun e => p.1 e || p.2 e) (cluster (fun e => p.1 e || p.2 e) 0) B) /
    ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)

/-- The near-bridge bracket. -/
noncomputable def brk (L : ℕ) (βy b : ℝ≥0)
    (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ p, brkInt F p ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))

/-! ### The split -/

theorem srcG_le (L : ℕ) (M₀ : ℝ) {t₁ t₂ t₃ : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop}
    (hcov : ∀ σ x s, t₁ σ x s ∨ t₂ σ x s ∨ t₃ σ x s) (ω σ : Bond → Bool)
    (A B C : Set (Fin 6 → ℤ)) :
    srcG L M₀ (fun _ _ _ => True) ω σ A B C ≤
      srcG L M₀ t₁ ω σ A B C + srcG L M₀ t₂ ω σ A B C + srcG L M₀ t₃ ω σ A B C := by
  unfold srcG
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine tsum_le_three fun u => tsum_le_three fun v => tsum_le_three fun s => ?_
  by_cases hc : (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C ∧
      Function.Injective (fun i => cluster ω (u i)) ∧
      Function.Injective (fun i => cluster ω (v i))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    rcases hcov σ (u 2) s with h | h | h <;> simp only [h, h1, h2, h3, h4, h5, and_self,
      ite_true] <;>
      first
      | exact le_add_right (le_add_right le_rfl)
      | exact le_add_right (le_add_left le_rfl)
      | exact le_add_left le_rfl
  · have hc' : ¬ ((u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C ∧
        Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) ∧ True) := fun h =>
      hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    rw [ite_eq_right (fun h => absurd h hc')]
    exact bot_le

theorem brkInt_src_le (L : ℕ) (M₀ : ℝ)
    {t₁ t₂ t₃ : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop}
    (hcov : ∀ σ x s, t₁ σ x s ∨ t₂ σ x s ∨ t₃ σ x s) (p : (Bond → Bool) × (Bond → Bool)) :
    brkInt (srcF L M₀ (fun _ _ _ => True)) p ≤
      brkInt (srcF L M₀ t₁) p + brkInt (srcF L M₀ t₂) p + brkInt (srcF L M₀ t₃) p := by
  unfold brkInt
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  refine tsum_le_three fun B => ?_
  unfold srcF
  exact tsum_le_three fun C => srcG_le L M₀ hcov _ _ _ _ _

theorem lintegral_le_three {μ : Measure ((Bond → Bool) × (Bond → Bool))}
    {f g h k : (Bond → Bool) × (Bond → Bool) → ℝ≥0∞} (hle : ∀ p, f p ≤ g p + h p + k p)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    ∫⁻ p, f p ∂μ ≤ ∫⁻ p, g p ∂μ + ∫⁻ p, h p ∂μ + ∫⁻ p, k p ∂μ := by
  calc ∫⁻ p, f p ∂μ ≤ ∫⁻ p, (g p + h p + k p) ∂μ := lintegral_mono hle
    _ = ∫⁻ p, (g p + h p) ∂μ + ∫⁻ p, k p ∂μ := lintegral_add_left' (hg.add hh) _
    _ = _ := by rw [lintegral_add_left' hg]

/-! ### Measurability of the tested integrands -/

private theorem ae_finite_late {L : ℕ} {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ p ∂(percolationMeasure L y).prod (percolationMeasure L (b - y)),
      ∀ x, (cluster (fun e => p.1 e || p.2 e) x).Finite := by
  apply ae_of_ae_map (f := fun p : (Bond → Bool) × (Bond → Bool) => fun e => p.1 e || p.2 e)
    (p := fun σ => ∀ x, (cluster σ x).Finite) Auxiliary243.measurable_late.aemeasurable
  rw [Auxiliary59.superposition_law L y b hyb]
  exact Auxiliary45.ae_all_clusters_finite hb

private theorem ae_cluster_elim {μ : Measure ((Bond → Bool) × (Bond → Bool))} (x : Fin 6 → ℤ)
    (hfin : ∀ᵐ p ∂μ, (cluster (fun e => p.1 e || p.2 e) x).Finite)
    (f : Set (Fin 6 → ℤ) → (Bond → Bool) × (Bond → Bool) → ℝ≥0∞)
    (hf : ∀ A : Finset (Fin 6 → ℤ), AEMeasurable (f A) μ) :
    AEMeasurable (fun p => f (cluster (fun e => p.1 e || p.2 e) x) p) μ := by
  let U (A : Finset (Fin 6 → ℤ)) :=
    {p : (Bond → Bool) × (Bond → Bool) |
      cluster (fun e => p.1 e || p.2 e) x = (A : Set (Fin 6 → ℤ))}
  have hm (A : Finset (Fin 6 → ℤ)) : MeasurableSet (U A) :=
    (measurableSet_cluster_eq x A).preimage Auxiliary243.measurable_late
  have hU : AEMeasurable (fun p => ∑' A : Finset (Fin 6 → ℤ), (U A).indicator (f A) p) μ :=
    AEMeasurable.tsum fun A : Finset (Fin 6 → ℤ) => (hf A).indicator (hm A)
  apply hU.congr
  filter_upwards [hfin] with p hp
  rw [tsum_eq_single hp.toFinset]
  · rw [Set.indicator_of_mem (show p ∈ U hp.toFinset from hp.coe_toFinset.symm),
      hp.coe_toFinset]
  · intro A hA
    apply Set.indicator_of_notMem
    exact fun h => hA (Finset.coe_inj.mp
      ((show cluster (fun e => p.1 e || p.2 e) x = _ from h).symm.trans hp.coe_toFinset.symm))

theorem measurableSet_injective (u : Fin 3 → Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | Function.Injective (fun i => cluster ω (u i))} := by
  have h : {ω : Bond → Bool | Function.Injective (fun i => cluster ω (u i))} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, {ω : Bond → Bool | u j ∈ cluster ω (u i) → i = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
    exact forall_congr' fun i => forall_congr' fun j => imp_congr
      ⟨fun he => he ▸ mem_cluster_self ω (u j), fun hm => (cluster_eq_of_mem hm).symm⟩ Iff.rfl
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (Bridge.measurable_cluster (u i) (measurableSet_mem (u j))).compl

theorem measurable_srcG (L : ℕ) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (htest : ∀ x s, MeasurableSet {σ | test σ x s}) (A B C : Set (Fin 6 → ℤ)) :
    Measurable (fun p : (Bond → Bool) × (Bond → Bool) =>
      srcG L M₀ test p.1 (fun e => p.1 e || p.2 e) A B C) := by
  unfold srcG
  refine Measurable.const_mul ?_ _
  refine Measurable.tsum fun u => Measurable.tsum fun v => Measurable.tsum fun s => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 := (measurableSet_injective (fun i => (u i).1)).preimage
    (measurable_fst : Measurable (Prod.fst : (Bond → Bool) × (Bond → Bool) → Bond → Bool))
  have h2 := (measurableSet_injective (fun i => (v i).1)).preimage
    (measurable_fst : Measurable (Prod.fst : (Bond → Bool) × (Bond → Bool) → Bond → Bool))
  have h3 := (htest (u 2) s).preimage Auxiliary243.measurable_late
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (h1.inter (h2.inter h3))))

private theorem size_ne_zero (σ : Bond → Bool) (x : Fin 6 → ℤ) :
    ((cluster σ x).encard : ℝ≥0∞) ≠ 0 :=
  fun h => Set.encard_ne_zero_of_mem (mem_cluster_self σ x) (ENat.toENNReal_eq_zero.mp h)

private theorem size_ne_top {A : Set (Fin 6 → ℤ)} (hA : A.Finite) :
    (A.encard : ℝ≥0∞) ≠ ⊤ := by
  rw [hA.encard_eq_coe]
  simp

/-- The double partition of a tested source summand into sums over sites. -/
private noncomputable def site2 (L : ℕ) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (A B C : Set (Fin 6 → ℤ)) (p : (Bond → Bool) × (Bond → Bool)) : ℝ≥0∞ :=
  if B = A then 0 else
    (if C = A then 0 else
      (if C = B then 0 else srcG L M₀ test p.1 (fun e => p.1 e || p.2 e) A B C) /
        (C.encard : ℝ≥0∞)) / (B.encard : ℝ≥0∞)

private theorem src_partition (L : ℕ) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (p : (Bond → Bool) × (Bond → Bool))
    (hp : ∀ x, (cluster (fun e => p.1 e || p.2 e) x).Finite) :
    brkInt (srcF L M₀ test) p =
      (∑' x : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
        site2 L M₀ test (cluster (fun e => p.1 e || p.2 e) 0)
          (cluster (fun e => p.1 e || p.2 e) x) (cluster (fun e => p.1 e || p.2 e) z) p) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) := by
  set σ : Bond → Bool := fun e => p.1 e || p.2 e with hσ
  set A := cluster σ 0 with hA
  unfold brkInt
  congr 1
  have hin (B : Set (Fin 6 → ℤ)) (hB : B ∈ clusters σ) :
      (B.encard : ℝ≥0∞) ≠ 0 ∧ (B.encard : ℝ≥0∞) ≠ ⊤ := by
    obtain ⟨x, rfl⟩ := hB
    exact ⟨size_ne_zero σ x, size_ne_top (hp x)⟩
  have hX (B : Set (Fin 6 → ℤ)) : srcF L M₀ test p.1 σ A B = ∑' z : Fin 6 → ℤ,
      (if cluster σ z = A then 0 else
        (if cluster σ z = B then 0 else srcG L M₀ test p.1 σ A B (cluster σ z)) /
          ((cluster σ z).encard : ℝ≥0∞)) := by
    refine Eq.trans ?_ (Auxiliary45.tsum_cluster_partition_except σ A (fun C =>
      (if C = B then 0 else srcG L M₀ test p.1 σ A B C) / (C.encard : ℝ≥0∞))).symm
    unfold srcF
    rw [tsum_subtype_congr (p := fun C => C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B)
      (q := fun C => (C ∈ clusters σ ∧ C ≠ A) ∧ C ≠ B) (fun C => and_assoc.symm)
      (srcG L M₀ test p.1 σ A B), tsum_subtype_and_ne (fun C => C ∈ clusters σ ∧ C ≠ A) B]
    refine tsum_congr fun C => ?_
    rw [ENNReal.mul_div_cancel (hin C.1 C.2.1).1 (hin C.1 C.2.1).2]
    split_ifs <;> rfl
  let H : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun B =>
    (∑' z : Fin 6 → ℤ, (if cluster σ z = A then 0 else
      (if cluster σ z = B then 0 else srcG L M₀ test p.1 σ A B (cluster σ z)) /
        ((cluster σ z).encard : ℝ≥0∞))) / (B.encard : ℝ≥0∞)
  have hR : (∑' x : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
      site2 L M₀ test A (cluster σ x) (cluster σ z) p) =
      ∑' x : Fin 6 → ℤ, (if cluster σ x = A then 0 else H (cluster σ x)) := by
    refine tsum_congr fun x => ?_
    unfold site2
    by_cases h : cluster σ x = A
    · simp [h]
    · simp only [h, ite_false, H]
      rw [div_eq_mul_inv _ ((cluster σ x).encard : ℝ≥0∞), ← ENNReal.tsum_mul_right]
      rfl
  rw [hR, Auxiliary45.tsum_cluster_partition_except σ A H]
  refine tsum_congr fun B => ?_
  simp only [H]
  rw [ENNReal.mul_div_cancel (hin B.1 B.2.1).1 (hin B.1 B.2.1).2, hX]

theorem aemeasurable_brkInt_src {L : ℕ} {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (M₀ : ℝ)
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (htest : ∀ x s, MeasurableSet {σ | test σ x s}) :
    AEMeasurable (brkInt (srcF L M₀ test))
      ((percolationMeasure L βy).prod (percolationMeasure L (b - βy))) := by
  have hf := ae_finite_late hyb hb
  have hm (x z : Fin 6 → ℤ) : AEMeasurable (fun p => site2 L M₀ test
      (cluster (fun e => p.1 e || p.2 e) 0) (cluster (fun e => p.1 e || p.2 e) x)
      (cluster (fun e => p.1 e || p.2 e) z) p)
      ((percolationMeasure L βy).prod (percolationMeasure L (b - βy))) := by
    refine ae_cluster_elim 0 (hf.mono fun p hp => hp 0)
      (fun A p => site2 L M₀ test A (cluster (fun e => p.1 e || p.2 e) x)
        (cluster (fun e => p.1 e || p.2 e) z) p) fun A => ?_
    refine ae_cluster_elim x (hf.mono fun p hp => hp x)
      (fun B p => site2 L M₀ test A B (cluster (fun e => p.1 e || p.2 e) z) p) fun B => ?_
    refine ae_cluster_elim z (hf.mono fun p hp => hp z)
      (site2 L M₀ test A B) fun C => ?_
    unfold site2
    split_ifs
    · exact aemeasurable_const
    · exact aemeasurable_const
    · exact aemeasurable_const
    · exact ((measurable_srcG L M₀ test htest A B C).div_const _).div_const _ |>.aemeasurable
  have hsize : Measurable (fun p : (Bond → Bool) × (Bond → Bool) =>
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)) :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).comp Auxiliary243.measurable_late
  have hsum : AEMeasurable (fun p => ∑' x : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ, site2 L M₀ test
      (cluster (fun e => p.1 e || p.2 e) 0) (cluster (fun e => p.1 e || p.2 e) x)
      (cluster (fun e => p.1 e || p.2 e) z) p)
      ((percolationMeasure L βy).prod (percolationMeasure L (b - βy))) :=
    AEMeasurable.tsum fun x => AEMeasurable.tsum fun z => hm x z
  refine (hsum.div hsize.aemeasurable).congr ?_
  filter_upwards [hf] with p hp
  exact (src_partition L M₀ test p hp).symm

/-! ### The small-middle-cut event -/

theorem measurableSet_pivotal (u v : Fin 6 → ℤ) (e : Bond) :
    MeasurableSet {ω : Bond → Bool | e ∈ pivotalBonds ω u v} := by
  have hv : MeasurableSet {ω : Bond → Bool | v ∈ cluster ω u} :=
    Bridge.measurable_cluster u (measurableSet_mem v)
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hv.inter (hv.preimage
      (show Measurable fun ω : Bond → Bool => Function.update ω e false by fun_prop)).compl)

theorem measurableSet_side_subset (u : Fin 6 → ℤ) (g e : Bond) :
    MeasurableSet {σ : Bond → Bool |
      cluster (Function.update σ g false) u ⊆ cluster (Function.update σ e false) u} := by
  have h : {σ : Bond → Bool |
      cluster (Function.update σ g false) u ⊆ cluster (Function.update σ e false) u} =
      ⋂ x : Fin 6 → ℤ, ({σ : Bond → Bool | x ∈ cluster (Function.update σ g false) u}ᶜ ∪
        {σ : Bond → Bool | x ∈ cluster (Function.update σ e false) u}) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.subset_def]
    exact forall_congr' fun x => imp_iff_not_or
  rw [h]
  refine MeasurableSet.iInter fun x => MeasurableSet.union ?_ ?_
  · exact ((Bridge.measurable_cluster u (measurableSet_mem x)).preimage
      (show Measurable fun ω : Bond → Bool => Function.update ω g false by fun_prop)).compl
  · exact (Bridge.measurable_cluster u (measurableSet_mem x)).preimage
      (show Measurable fun ω : Bond → Bool => Function.update ω e false by fun_prop)

/-- The small-middle-cut event of the large-piece input is measurable. -/
theorem measurableSet_smallCut (m : ℕ) (R : ℝ) (u s : Fin 6 → ℤ) :
    MeasurableSet {σ : Bond → Bool | ∃ e ∈ pivotalBonds σ u s,
      let side (g : Bond) := cluster (Function.update σ g false) u
      let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
      m ≤ 3 * rank ∧ 3 * rank ≤ 2 * m ∧
      ((side e).encard : ℝ≥0∞) ⊓
        ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal R} := by
  have h : {σ : Bond → Bool | ∃ e ∈ pivotalBonds σ u s,
      let side (g : Bond) := cluster (Function.update σ g false) u
      let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
      m ≤ 3 * rank ∧ 3 * rank ≤ 2 * m ∧
      ((side e).encard : ℝ≥0∞) ⊓
        ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal R} =
      ⋃ e : Bond, ({σ : Bond → Bool | e ∈ pivotalBonds σ u s} ∩
        ({σ : Bond → Bool | m ≤ 3 * ({g ∈ pivotalBonds σ u s |
            cluster (Function.update σ g false) u ⊆ cluster (Function.update σ e false) u} :
              Set Bond).ncard ∧
          3 * ({g ∈ pivotalBonds σ u s |
            cluster (Function.update σ g false) u ⊆ cluster (Function.update σ e false) u} :
              Set Bond).ncard ≤ 2 * m} ∩
        {σ : Bond → Bool | ((cluster (Function.update σ e false) u).encard : ℝ≥0∞) ⊓
          ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal R})) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
  rw [h]
  refine MeasurableSet.iUnion fun e => (measurableSet_pivotal u s e).inter
    (MeasurableSet.inter ?_ ?_)
  · have hset : Measurable fun σ : Bond → Bool => ({g ∈ pivotalBonds σ u s |
        cluster (Function.update σ g false) u ⊆ cluster (Function.update σ e false) u} :
          Set Bond) := by
      apply Measurable.of_mem
      intro g
      apply measurableSet_setOfPred.mp
      exact (measurableSet_pivotal u s g).inter (measurableSet_side_subset u g e)
    exact (measurable_ncard.comp hset) (MeasurableSet.of_discrete
      (s := {k : ℕ | m ≤ 3 * k ∧ 3 * k ≤ 2 * m}))
  · have h1 : Measurable fun σ : Bond → Bool =>
        ((cluster (Function.update σ e false) u).encard : ℝ≥0∞) :=
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster u)).comp
        (show Measurable fun ω : Bond → Bool => Function.update ω e false by fun_prop)
    have h2 : Measurable fun σ : Bond → Bool =>
        ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) :=
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster s)).comp
        (show Measurable fun ω : Bond → Bool => Function.update ω e false by fun_prop)
    exact measurableSet_le (h1.min h2) measurable_const

/-! ### The excess -/

/-- The separated triples of the statements. -/
noncomputable def trip (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
    if Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) then
      ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0

theorem trip_le (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) :
    trip L ω A B ≤ mergeRate L A B ^ 3 := by
  unfold trip
  calc _ ≤ ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) := by
        refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
        split_ifs
        · exact le_rfl
        · exact bot_le
    _ = _ := by
        rw [Auxiliary243.tsum_pi_prod (fun (a : A) (b : B) => ENNReal.ofReal (interaction L (b.1 - a.1))) 3]
        rfl

theorem excess_le {βy b : ℝ≥0} {L : ℕ} {N : ℝ≥0∞} (hN0 : N ≠ 0) (hNt : N ≠ ⊤)
    (hTt : ∫⁻ p, brkInt (fun _ _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
      (mergeRate L A B) ^ 3) p ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))
        < ⊤) :
    brk L βy b (fun ω _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
        (mergeRate L A B ^ 3 - trip L ω A B)) ≤
      N * ((∫⁻ p, brkInt (fun _ _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
            (mergeRate L A B) ^ 3) p
            ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) / N -
          (∫⁻ p, brkInt (fun ω _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
            trip L ω A B) p
            ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) / N) := by
  set μ := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
  set T := ∫⁻ p, brkInt (fun _ _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
    (mergeRate L A B) ^ 3) p ∂μ with hT
  set S := ∫⁻ p, brkInt (fun ω _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
    trip L ω A B) p ∂μ with hS
  have hST : S ≤ T := by
    refine lintegral_mono fun p => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
    dsimp only
    gcongr
    exact trip_le L _ _ _
  have hsum : brk L βy b (fun ω _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
      (mergeRate L A B ^ 3 - trip L ω A B)) + S ≤ T := by
    refine le_trans (le_lintegral_add _ _) (le_of_eq (lintegral_congr fun p => ?_))
    unfold brkInt
    rw [ENNReal.div_add_div_same, ← tsum_add]
    congr 1
    refine tsum_congr fun B => ?_
    rw [← mul_add, tsub_add_cancel_of_le (trip_le L _ _ _)]
  rw [ENNReal.mul_sub (fun _ _ => hNt), ENNReal.mul_div_cancel hN0 hNt,
    ENNReal.mul_div_cancel hN0 hNt]
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hTt.ne hST) hsum

/-! ### The free-box brackets at `N = none` -/

/-- The bracket with the trivially true presence test of the free boxes. -/
noncomputable def brkP (L : ℕ) (βy b : ℝ≥0) (S : ℕ → Set (Fin 6 → ℤ))
    (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (fun e => p.1 e || p.2 e) ∧
      B ≠ cluster (fun e => p.1 e || p.2 e) 0 ∧ ∀ n : ℕ, (none : Option ℕ) = some n → B ⊆ S n},
    F p.1 (fun e => p.1 e || p.2 e) (cluster (fun e => p.1 e || p.2 e) 0) B) /
    ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
    ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))

theorem brkP_eq (L : ℕ) (βy b : ℝ≥0) (S : ℕ → Set (Fin 6 → ℤ))
    (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    brkP L βy b S F = brk L βy b F := by
  unfold brkP brk brkInt
  refine lintegral_congr fun p => ?_
  congr 1
  exact tsum_subtype_congr (fun B => by simp) _

/-- The tested source summand with the trivially true presence test. -/
noncomputable def srcFP (L : ℕ) (M₀ : ℝ) (S : ℕ → Set (Fin 6 → ℤ))
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop)
    (ω σ : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧
      ∀ n : ℕ, (none : Option ℕ) = some n → C ⊆ S n},
    srcG L M₀ test ω σ A B C.1

theorem srcFP_eq (L : ℕ) (M₀ : ℝ) (S : ℕ → Set (Fin 6 → ℤ))
    (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :
    srcFP L M₀ S test = srcF L M₀ test := by
  funext ω σ A B
  unfold srcFP srcF
  exact tsum_subtype_congr (fun C => by simp) _

end Auxiliary427

end Z6
