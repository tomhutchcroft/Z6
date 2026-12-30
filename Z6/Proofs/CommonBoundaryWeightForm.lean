module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Defs.Sec5
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Foundations.CovarianceSign
import Z6.Foundations.RootedLaw
import Z6.Foundations.Brackets

/-!
# The common boundary weight form

ana:kappa-form
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary257

/-! ### The cluster decomposition of the marked contact kernel -/

theorem clusterOff_eq_empty_of_mem {U : Finset (Fin 6 → ℤ)} {ω : Bond → Bool} {u : Fin 6 → ℤ}
    (hu : u ∈ U) : clusterOff U ω u = ∅ := by
  ext y
  simp [clusterOff, hu]

theorem clusterOff_of_notMem {U : Finset (Fin 6 → ℤ)} {ω : Bond → Bool} {u : Fin 6 → ℤ}
    (hu : u ∉ U) : clusterOff U ω u = cluster (closeAt U ω) u := by
  ext y
  simp [clusterOff, hu]

theorem notMem_of_mem_cluster_closeAt {C : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {x y : Fin 6 → ℤ} (hx : x ∉ C) (hy : y ∈ cluster (closeAt C ω) x) : y ∉ C := by
  classical
  rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨b, -, hne, hb⟩
  · exact hx
  · intro hyC
    unfold closeAt at hb
    rw [ite_eq_left ⟨y, hyC, Sym2.mem_mk_right b y⟩] at hb
    exact Bool.false_ne_true hb

theorem tsum_congr_set {c : (Fin 6 → ℤ) → ℝ≥0∞} {S T : Set (Fin 6 → ℤ)} (h : S = T) :
    ∑' v : S, c v = ∑' v : T, c v := by
  subst h
  rfl

theorem tsum_clustersOff_eq (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (a c : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' E : clustersOff U ω, (∑' x : (E : Set (Fin 6 → ℤ)), a x) *
        (∑' x : (E : Set (Fin 6 → ℤ)), c x) =
      ∑' u, a u * ∑' v : clusterOff U ω u, c v := by
  classical
  set φ : (Fin 6 → ℤ) → Set (Fin 6 → ℤ) := fun u => clusterOff U ω u with hφ
  have hterm : ∀ u, φ u ∉ clustersOff U ω → a u * ∑' v : φ u, c v = 0 := by
    intro u hu
    by_cases huU : u ∈ U
    · have : φ u = ∅ := clusterOff_eq_empty_of_mem huU
      rw [tsum_congr_set (c := c) this]
      simp
    · exact absurd ⟨u, huU, clusterOff_of_notMem huU⟩ hu
  have hfib : ∀ E ∈ clustersOff U ω, φ ⁻¹' {E} = E := by
    rintro E ⟨x, hxU, rfl⟩
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hφ]
    constructor
    · intro h
      have hu : u ∉ U := by
        intro huU
        rw [clusterOff_eq_empty_of_mem huU] at h
        exact (Set.eq_empty_iff_forall_notMem.1 h.symm) x (mem_cluster_self _ x)
      rw [clusterOff_of_notMem hu] at h
      rw [← h]
      exact mem_cluster_self _ u
    · intro h
      have hu : u ∉ U := notMem_of_mem_cluster_closeAt hxU h
      rw [clusterOff_of_notMem hu]
      exact cluster_eq_of_mem h
  rw [← tsum_fiberwise (fun u => a u * ∑' v : clusterOff U ω u, c v) φ]
  rw [← tsum_subtype_eq_of_support_subset (s := clustersOff U ω)
    (f := fun E : Set (Fin 6 → ℤ) => ∑' u : φ ⁻¹' {E}, a u * ∑' v : clusterOff U ω u, c v)]
  · refine tsum_congr fun E => ?_
    obtain ⟨E, hE⟩ := E
    have h1 : ∀ u : φ ⁻¹' {E}, a u * ∑' v : clusterOff U ω u, c v =
        a u * ∑' v : (E : Set (Fin 6 → ℤ)), c v := by
      intro u
      have hu : φ u = E := u.2
      rw [show (∑' v : clusterOff U ω u, c v) = ∑' v : (E : Set (Fin 6 → ℤ)), c v from
        tsum_congr_set hu]
    simp only [h1]
    rw [ENNReal.tsum_mul_right, tsum_congr_set_coe a (hfib E hE)]
  · intro E hE
    by_contra hEc
    apply hE
    refine (tsum_eq_zero_iff).2 fun u => ?_
    have hu : φ u = E := u.2
    rw [show (∑' v : clusterOff U ω u, c v) = ∑' v : φ u, c v from rfl]
    exact hterm u (by rw [hu]; exact hEc)

theorem toReal_tsum_ofReal {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x, ENNReal.ofReal (f x)).toReal = ∑' x, f x := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun x => ENNReal.toReal_ofReal (hf x)

theorem tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∑' x, ENNReal.ofReal (f x) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]
  exact ENNReal.ofReal_ne_top

theorem tsum_subtype_ofReal_ne_top {f : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Summable f) (E : Set (Fin 6 → ℤ)) : ∑' x : E, ENNReal.ofReal (f x) ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_ofReal_ne_top hf0 hf)
    (tsum_comp_le_tsum_of_injective Subtype.val_injective fun x => ENNReal.ofReal (f x))

theorem kernel_integrand_eq (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) {a c : (Fin 6 → ℤ) → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hc0 : ∀ x, 0 ≤ c x) (ha : Summable a) (hc : Summable c) :
    (∑' E : clustersOff U ω, ∑' x : (E : Set (Fin 6 → ℤ)), ∑' x' : (E : Set (Fin 6 → ℤ)),
        (a x : ℂ) * (c x' : ℂ) * 1) =
      (((∑' u, ENNReal.ofReal (a u) * ∑' v : clusterOff U ω u, ENNReal.ofReal (c v)).toReal : ℝ) :
        ℂ) := by
  rw [← tsum_clustersOff_eq U ω (fun u => ENNReal.ofReal (a u)) (fun u => ENNReal.ofReal (c u)),
    ENNReal.tsum_toReal_eq (fun E => ENNReal.mul_ne_top
      (tsum_subtype_ofReal_ne_top ha0 ha _) (tsum_subtype_ofReal_ne_top hc0 hc _)),
    Complex.ofReal_tsum]
  refine tsum_congr fun E => ?_
  rw [ENNReal.toReal_mul, toReal_tsum_ofReal (f := fun x : (E : Set (Fin 6 → ℤ)) => a x) (fun x => ha0 x),
    toReal_tsum_ofReal (f := fun x : (E : Set (Fin 6 → ℤ)) => c x) (fun x => hc0 x),
    Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun x' => ?_
  rw [mul_one]

theorem measurableSet_mem_clusterOff (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | v ∈ clusterOff U ω u} := by
  by_cases hu : u ∈ U
  · simp [clusterOff_eq_empty_of_mem hu]
  · simp only [clusterOff_of_notMem hu]
    exact (measurable_clusterOff U u) (measurableSet_mem v)

theorem attachWeight_nonneg (L : ℕ) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    0 ≤ attachWeight L A x :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem summable_attachWeight (L : ℕ) (A : Finset (Fin 6 → ℤ)) : Summable (attachWeight L A) := by
  unfold attachWeight
  refine summable_sum fun a _ => ?_
  exact (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

theorem markedContactKernel_one (L : ℕ) (β : ℝ≥0) (A D : Finset (Fin 6 → ℤ)) :
    markedContactKernel L β (fun _ _ _ _ => 1) A D =
      ((∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ D) u v *
          ENNReal.ofReal (attachWeight L D v)).toReal : ℝ) := by
  classical
  set U := A ∪ D with hU
  set a : (Fin 6 → ℤ) → ℝ≥0∞ := fun u => ENNReal.ofReal (attachWeight L A u)
  set c : (Fin 6 → ℤ) → ℝ≥0∞ := fun u => ENNReal.ofReal (attachWeight L D u)
  set S : (Bond → Bool) → ℝ≥0∞ := fun ω => ∑' u, a u * ∑' v : clusterOff U ω u, c v with hS
  have hmeasK : ∀ u, Measurable fun ω : Bond → Bool => ∑' v : clusterOff U ω u, c v := by
    intro u
    have : (fun ω : Bond → Bool => ∑' v : clusterOff U ω u, c v) =
        fun ω => ∑' v, (if v ∈ clusterOff U ω u then c v else 0) := by
      funext ω
      rw [tsum_subtype (clusterOff U ω u) c]
      simp only [Set.indicator_apply]
    rw [this]
    refine Measurable.tsum fun v => ?_
    exact Measurable.ite (measurableSet_mem_clusterOff U u v) measurable_const measurable_const
  have hmeasS : Measurable S := Measurable.tsum fun u => (hmeasK u).const_mul _
  have hAa : ∑' u, a u ≠ ⊤ :=
    tsum_ofReal_ne_top (attachWeight_nonneg L A) (summable_attachWeight L A)
  have hCc : ∑' u, c u ≠ ⊤ :=
    tsum_ofReal_ne_top (attachWeight_nonneg L D) (summable_attachWeight L D)
  have hSfin : ∀ ω, S ω ≠ ⊤ := by
    intro ω
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hAa hCc) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun u => mul_le_mul_right ?_ _
    exact tsum_comp_le_tsum_of_injective Subtype.val_injective c
  have hint : ∀ ω, (∑' E : clustersOff U ω, ∑' x : (E : Set (Fin 6 → ℤ)),
      ∑' x' : (E : Set (Fin 6 → ℤ)),
        ((attachWeight L A x : ℝ) : ℂ) * ((attachWeight L D x' : ℝ) : ℂ) *
          (fun (_ : Bond → Bool) (_ : Set (Fin 6 → ℤ)) (_ : Fin 6 → ℤ) (_ : Fin 6 → ℤ) =>
            (1 : ℂ)) (closeAt U ω) E x x') = (((S ω).toReal : ℝ) : ℂ) := fun ω =>
    kernel_integrand_eq U ω (attachWeight_nonneg L A) (attachWeight_nonneg L D)
      (summable_attachWeight L A) (summable_attachWeight L D)
  unfold markedContactKernel
  rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_complex_ofReal,
    integral_toReal hmeasS.aemeasurable (Filter.Eventually.of_forall fun ω => (hSfin ω).lt_top)]
  congr 2
  rw [hS, lintegral_tsum fun u => (hmeasK u).const_mul _ |>.aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_const_mul _ (hmeasK u)]
  have hv : ∀ ω : Bond → Bool, ∑' v : clusterOff U ω u, c v =
      ∑' v, {ω' : Bond → Bool | v ∈ clusterOff U ω' u}.indicator (fun _ => c v) ω := by
    intro ω
    rw [tsum_subtype (clusterOff U ω u) c]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [hv]
  rw [lintegral_tsum fun v => (measurable_const.indicator
    (measurableSet_mem_clusterOff U u v)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [lintegral_indicator_const (measurableSet_mem_clusterOff U u v), twoPointOff]
  ring

theorem finset_vadd_eq_image (z : Fin 6 → ℤ) (C : Finset (Fin 6 → ℤ)) :
    z +ᵥ C = C.image (· + z) := by
  ext x
  simp only [Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image]
  constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, add_comm _ _⟩

theorem block_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
    (hcov : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A) :
    (finLift fun A : Finset (Fin 6 → ℤ) =>
      volumeBiasedComplex L β (fun _ B => finLift (fun B' : Finset (Fin 6 → ℤ) =>
        (∑' z : Fin 6 → ℤ,
          ((∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
            ENNReal.ofReal (attachWeight L A u) *
              twoPointOff L β (A ∪ B'.image (· + z)) u v *
              ENNReal.ofReal (attachWeight L (B'.image (· + z)) v)).toReal : ℂ) *
            mFourier z θ * f (B' : Set (Fin 6 → ℤ))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * B'.card : ℝ) : ℂ)) B)) =
      markedBlock L β (fun _ _ _ _ => 1) f := by
  unfold markedBlock
  refine congrArg finLift (funext fun A => ?_)
  refine congrArg (volumeBiasedComplex L β) (funext fun ω => ?_)
  refine congrArg finLift (funext fun C => ?_)
  congr 1
  refine tsum_congr fun z => ?_
  rw [markedContactKernel_one, finset_vadd_eq_image, Finset.coe_image,
    hcov z (C : Set (Fin 6 → ℤ)), mul_assoc]

/-- `f` read as zero on infinite sets. -/
noncomputable def fFin (f : Set (Fin 6 → ℤ) → ℂ) : Set (Fin 6 → ℤ) → ℂ :=
  fun A => if A.Finite then f A else 0

theorem fFin_of_finite {f : Set (Fin 6 → ℤ) → ℂ} {A : Set (Fin 6 → ℤ)} (hA : A.Finite) :
    fFin f A = f A := by
  simp [fFin, hA]

theorem fFin_of_infinite {f : Set (Fin 6 → ℤ) → ℂ} {A : Set (Fin 6 → ℤ)} (hA : ¬ A.Finite) :
    fFin f A = 0 := by
  simp [fFin, hA]

theorem norm_fFin_le (f : Set (Fin 6 → ℤ) → ℂ) (A : Set (Fin 6 → ℤ)) :
    ‖fFin f A‖ ≤ ‖f A‖ := by
  by_cases h : A.Finite
  · rw [fFin_of_finite h]
  · rw [fFin_of_infinite h]
    simp

theorem encard_toReal_of_infinite {A : Set (Fin 6 → ℤ)} (h : ¬ A.Finite) :
    ((A.encard : ℝ≥0∞)).toReal = 0 := by
  rw [Set.Infinite.encard_eq h]
  simp

theorem enc_mul_eq {A : Set (Fin 6 → ℤ)} {x y : ℂ} (h : A.Finite → x = y) :
    (((A.encard : ℝ≥0∞)).toReal : ℂ) * x = (((A.encard : ℝ≥0∞)).toReal : ℂ) * y := by
  by_cases hA : A.Finite
  · rw [h hA]
  · rw [encard_toReal_of_infinite hA]
    simp

theorem fFin_cov {θ : UnitAddTorus (Fin 6)} {f : Set (Fin 6 → ℤ) → ℂ} (hf : IsCovariant θ f)
    (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    fFin f ((· + z) '' A) = mFourier z θ * fFin f A := by
  have hfin : ((· + z) '' A).Finite ↔ A.Finite :=
    Set.finite_image_iff (add_left_injective z).injOn
  have himg : ((· + z) '' A) = z +ᵥ A := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, add_comm _ _⟩
  by_cases hA : A.Finite
  · rw [fFin_of_finite hA, fFin_of_finite (hfin.2 hA), himg]
    exact hf A hA z
  · rw [fFin_of_infinite hA, fFin_of_infinite (fun h => hA (hfin.1 h))]
    simp

theorem contactOperator_fFin (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℂ) :
    contactOperator L β f = contactOperator L β (fFin f) := by
  unfold contactOperator
  refine congrArg finLift (funext fun A => ?_)
  congr 2
  funext ω
  refine tsum_congr fun B => ?_
  rw [mul_assoc, mul_assoc]
  exact enc_mul_eq fun h => by rw [fFin_of_finite h]

theorem markedBlock_fFin (L : ℕ) (β : ℝ≥0) (g : ContactMultiplier)
    (f : Set (Fin 6 → ℤ) → ℂ) : markedBlock L β g f = markedBlock L β g (fFin f) := by
  unfold markedBlock
  refine congrArg finLift (funext fun A => ?_)
  refine congrArg (volumeBiasedComplex L β) (funext fun ω => ?_)
  refine congrArg finLift (funext fun C => ?_)
  simp only [fFin_of_finite (Finset.finite_toSet _)]

theorem ae_cluster_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite := by
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  rw [← Set.encard_ne_top_iff]
  intro h
  exact hω (by rw [h]; rfl)

theorem volumeBiased_congr {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F₁ F₂ : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty → F₁ A = F₂ A) :
    volumeBiased L β F₁ = volumeBiased L β F₂ := by
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_cluster_finite hβ).mono fun ω hω => ?_)
  show _ * F₁ _ = _ * F₂ _
  rw [h _ hω ⟨0, mem_cluster_self ω 0⟩]

theorem ae_rootedLaw_finite (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ p ∂rootedLaw L β, p.1.Finite := by
  rw [rootedLaw, Measure.ae_sum_iff]
  intro i
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  simp

theorem aemeasurable_rootedLaw {α : Type*} [MeasurableSpace α] (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → α) : AEMeasurable F (rootedLaw L β) := by
  rw [rootedLaw, aemeasurable_sum_measure_iff]
  intro i
  by_cases h : (percolationMeasure L β {ω | cluster ω 0 = (i.1 : Set (Fin 6 → ℤ)) ∧
      i.2 ∈ cluster ω 0} / susceptibility L β) = 0
  · rw [h, zero_smul]
    exact aemeasurable_zero_measure
  · rw [aemeasurable_smul_measure_iff h]
    exact aemeasurable_dirac

theorem lintegral_fst_rootedLaw {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, F p.1 ∂rootedLaw L β = volumeBiased L β F := by
  rw [lintegral_rootedLaw_eq_volumeBiased hβ]
  refine volumeBiased_congr hβ fun A hA hne => ?_
  have h0 : (A.encard : ℝ≥0∞) ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    exact_mod_cast Set.encard_ne_zero.2 ⟨x, hx⟩
  have hT : (A.encard : ℝ≥0∞) ≠ ⊤ := by
    rw [Set.Finite.encard_eq_coe_toFinset_card hA]
    exact ENNReal.natCast_ne_top _
  have : ∑' _ : A, F A = (A.encard : ℝ≥0∞) * F A := by
    rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right]
    simp
  rw [this, ← mul_assoc, ENNReal.inv_mul_cancel h0 hT, one_mul]

theorem holder_core {α : Type*} [MeasurableSpace α] (μ : Measure α) (U e : α → ℝ≥0∞) (s : ℝ≥0∞)
    (hU : AEMeasurable U μ) (he : AEMeasurable e μ) (hes : ∀ᵐ x ∂μ, e x ≤ s) (m : ℝ)
    (hm : 1 ≤ m) :
    ∫⁻ x, U x * e x ^ 2 ∂μ ≤ (∫⁻ x, U x ^ m ∂μ) ^ (1 / m) * s ^ (2 / m) *
      (∫⁻ x, e x ^ 2 ∂μ) ^ (1 - 1 / m) := by
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hs2 : ∀ᵐ x ∂μ, e x ^ 2 ≤ s ^ 2 := hes.mono fun x hx => pow_le_pow_left' hx 2
  have hs2' : s ^ (2 : ℝ) = s ^ 2 := by exact_mod_cast ENNReal.rpow_natCast s 2
  have he2' : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    exact_mod_cast ENNReal.rpow_natCast x 2
  rcases hm.eq_or_lt with rfl | hm1
  · have h1 : ∫⁻ x, U x * e x ^ 2 ∂μ ≤ ∫⁻ x, U x * s ^ 2 ∂μ :=
      lintegral_mono_ae (hs2.mono fun x hx => mul_le_mul_right hx _)
    rw [lintegral_mul_const'' _ hU] at h1
    simpa [hs2'] using h1
  · set q : ℝ := m / (m - 1) with hq
    have hpq : m.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hm1).2 rfl
    have hm1' : m - 1 ≠ 0 := by linarith
    have hq1 : 1 / q = 1 - 1 / m := by
      rw [hq]; field_simp
    have hmq : (2 - 2 / m) * q = 2 := by
      rw [hq]; field_simp
    have ha : 2 / m * m = 2 := by field_simp
    have hae : 0 ≤ 2 / m := by positivity
    have hae2 : 0 ≤ 2 - 2 / m := by
      have : 2 / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith
      linarith
    have hsplit : ∀ x, U x * e x ^ 2 = (U x * e x ^ (2 / m)) * e x ^ (2 - 2 / m) := by
      intro x
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hae hae2, show 2 / m + (2 - 2 / m) = (2:ℝ) by ring,
        he2']
    have hf : AEMeasurable (fun x => U x * e x ^ (2 / m)) μ :=
      hU.mul (he.pow_const _)
    have hg : AEMeasurable (fun x => e x ^ (2 - 2 / m)) μ := he.pow_const _
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
    have hfm : ∀ x, (U x * e x ^ (2 / m)) ^ m = U x ^ m * e x ^ 2 := by
      intro x
      rw [ENNReal.mul_rpow_of_nonneg _ _ hm0.le, ← ENNReal.rpow_mul, ha, he2']
    have hgq : ∀ x, (e x ^ (2 - 2 / m)) ^ q = e x ^ 2 := by
      intro x
      rw [← ENNReal.rpow_mul, hmq, he2']
    have hmain : ∫⁻ x, U x * e x ^ 2 ∂μ ≤ (∫⁻ x, (U x * e x ^ (2 / m)) ^ m ∂μ) ^ (1 / m) *
        (∫⁻ x, (e x ^ (2 - 2 / m)) ^ q ∂μ) ^ (1 / q) := by
      refine le_trans (le_of_eq (lintegral_congr fun x => hsplit x)) hH
    simp_rw [hfm, hgq, hq1] at hmain
    refine hmain.trans ?_
    gcongr ?_ * _
    have h2 : ∫⁻ x, U x ^ m * e x ^ 2 ∂μ ≤ (∫⁻ x, U x ^ m ∂μ) * s ^ 2 := by
      rw [← lintegral_mul_const'' _ (hU.pow_const _)]
      exact lintegral_mono_ae (hs2.mono fun x hx => mul_le_mul_right hx _)
    calc (∫⁻ x, U x ^ m * e x ^ 2 ∂μ) ^ (1 / m) ≤ ((∫⁻ x, U x ^ m ∂μ) * s ^ 2) ^ (1 / m) :=
          ENNReal.rpow_le_rpow h2 (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          congr 2
          push_cast
          ring

theorem holder_part {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u : Set (Fin 6 → ℤ) → ℝ≥0∞) (f : Set (Fin 6 → ℤ) → ℂ) (m : ℝ) (hm : 1 ≤ m) :
    volumeBiased L β (fun A => u A * (‖f A‖₊ : ℝ≥0∞) ^ 2) ≤
      volumeBiased L β (fun A => u A ^ m) ^ (1 / m) *
        (eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)) ^ (2 / m) *
        volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1 - 1 / m) := by
  rw [← lintegral_fst_rootedLaw hβ (fun A => u A * (‖f A‖₊ : ℝ≥0∞) ^ 2),
    ← lintegral_fst_rootedLaw hβ (fun A => u A ^ m),
    ← lintegral_fst_rootedLaw hβ (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2)]
  refine holder_core (rootedLaw L β) (fun p => u p.1) (fun p => (‖f p.1‖₊ : ℝ≥0∞)) _
    (aemeasurable_rootedLaw L β _) (aemeasurable_rootedLaw L β _) ?_ m hm
  have := eNorm_ae_le_eLpNormEssSup (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1)
    (rootedLaw L β)
  have hms : AEStronglyMeasurable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1)
      (rootedLaw L β) := (aemeasurable_rootedLaw L β _).aestronglyMeasurable
  rw [eLpNorm_exponent_top hms]
  exact this

/-- The explicit coefficient of the point mass at a triple in `𝓜`. -/
noncomputable def cM (L : ℕ) (β : ℝ≥0)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (q.1 : Set (Fin 6 → ℤ))} / (q.1.card : ℝ≥0∞) *
      (percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} *
        ((q.2.1.encard : ℝ≥0∞) * mergeRate L q.1 q.2.1)) *
      (percolationMeasure L β {ω | q.2.2 ∈ clustersOff q.1 ω} *
        ((q.2.2.encard : ℝ≥0∞) * mergeRate L q.1 q.2.2)) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

theorem lintegral_boundaryMeasure (L : ℕ) (β : ℝ≥0)
    (F : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ q, F q ∂boundaryMeasure L β = ∑' q, cM L β q * F q := by
  rw [boundaryMeasure, lintegral_sum_measure]
  refine tsum_congr fun q => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

theorem cM_swap (L : ℕ) (β : ℝ≥0)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :
    cM L β (q.1, q.2.2, q.2.1) = cM L β q := by
  unfold cM
  ring

theorem overlapFactor_swap (L : ℕ) (β : ℝ≥0)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :
    overlapFactor L β (q.1, q.2.2, q.2.1) = overlapFactor L β q := by
  simp only [overlapFactor, Set.inter_comm q.2.2 q.2.1]

theorem lintegral_swap (L : ℕ) (β : ℝ≥0) (G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ q, G q.2.2 * overlapFactor L β q ∂boundaryMeasure L β =
      ∫⁻ q, G q.2.1 * overlapFactor L β q ∂boundaryMeasure L β := by
  rw [lintegral_boundaryMeasure, lintegral_boundaryMeasure]
  let e : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) ≃
      Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) :=
    ⟨fun q => (q.1, q.2.2, q.2.1), fun q => (q.1, q.2.2, q.2.1), fun q => rfl, fun q => rfl⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun q => ?_
  have h1 := cM_swap L β q
  have h2 := overlapFactor_swap L β q
  simp only [e, Equiv.coe_fn_mk] at h1 h2 ⊢
  rw [h1, h2]

theorem bw_nonneg (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (A B : Set (Fin 6 → ℤ)) :
    0 ≤ 1 - Real.exp (-((β : ℝ) * (mergeRate L C (A ∩ B)).toReal)) := by
  have : Real.exp (-((β : ℝ) * (mergeRate L C (A ∩ B)).toReal)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg β.coe_nonneg (ENNReal.toReal_nonneg (a := mergeRate L C (A ∩ B)))
    linarith
  linarith

theorem two_mul_le_sq_add (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

theorem re_integral_le (L : ℕ) (β : ℝ≥0) (f' : Set (Fin 6 → ℤ) → ℂ)
    (hint : Integrable (fun q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) =>
      conj (f' q.2.1) * f' q.2.2 *
        ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ))
      (boundaryMeasure L β))
    (hX : ∫⁻ q, (‖f' q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q ∂boundaryMeasure L β ≠ ⊤) :
    (∫ q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ),
      conj (f' q.2.1) * f' q.2.2 *
        ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ)
        ∂boundaryMeasure L β).re ≤
      (∫⁻ q, (‖f' q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q ∂boundaryMeasure L β).toReal := by
  set X := ∫⁻ q, (‖f' q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q ∂boundaryMeasure L β with hXdef
  have hnorm : ∀ q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ),
      ‖conj (f' q.2.1) * f' q.2.2 *
        ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ)‖ₑ =
        (‖f' q.2.1‖₊ : ℝ≥0∞) * (‖f' q.2.2‖₊ : ℝ≥0∞) * overlapFactor L β q := by
    intro q
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (bw_nonneg L β _ _ _)]
    have hc : ‖(starRingEnd ℂ) (f' q.2.1)‖ₑ = ‖f' q.2.1‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    rw [hc]
    simp only [overlapFactor]
    rfl
  have hswap := lintegral_swap L β (fun A => (‖f' A‖₊ : ℝ≥0∞) ^ 2)
  rw [lintegral_boundaryMeasure, lintegral_boundaryMeasure] at hswap
  have hY : ∫⁻ q, ‖conj (f' q.2.1) * f' q.2.2 *
        ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ)‖ₑ
          ∂boundaryMeasure L β ≤ X := by
    simp_rw [hnorm]
    rw [lintegral_boundaryMeasure]
    rw [← ENNReal.mul_le_mul_iff_right (two_ne_zero) ENNReal.ofNat_ne_top (a := 2), ← ENNReal.tsum_mul_left]
    calc ∑' q, 2 * (cM L β q * ((‖f' q.2.1‖₊ : ℝ≥0∞) * (‖f' q.2.2‖₊ : ℝ≥0∞) * overlapFactor L β q))
        ≤ ∑' q, (cM L β q * ((‖f' q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q) +
            cM L β q * ((‖f' q.2.2‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q)) := by
          refine tsum_le_tsum fun q => ?_
          rw [← mul_add, ← add_mul]
          calc _ = cM L β q * (2 * ((‖f' q.2.1‖₊ : ℝ≥0∞) * (‖f' q.2.2‖₊ : ℝ≥0∞)) *
                overlapFactor L β q) := by ring
            _ ≤ _ := by gcongr; exact two_mul_le_sq_add _ _
      _ = 2 * X := by
          rw [tsum_add, hswap, hXdef, lintegral_boundaryMeasure, two_mul]
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  calc
    _ = _ := integral_norm_eq_lintegral_eNorm hint.1
    _ ≤ X.toReal := ENNReal.toReal_mono hX hY

theorem norm_mFourier_eq_one (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) : ‖mFourier z θ‖ = 1 := by
  simp [mFourier, fourier_apply, norm_prod]

theorem fFin_vadd {θ : UnitAddTorus (Fin 6)} {f : Set (Fin 6 → ℤ) → ℂ} (hf : IsCovariant θ f)
    (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    fFin f (z +ᵥ A) = mFourier z θ * fFin f A := by
  have himg : ((· + z) '' A) = z +ᵥ A := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, add_comm _ _⟩
  rw [← himg]
  exact fFin_cov hf z A

theorem enorm_integrand_one (L : ℕ) (β : ℝ≥0)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :
    ‖conj (1 : ℂ) * 1 *
      ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ)‖ₑ =
      overlapFactor L β q := by
  simp only [map_one, one_mul]
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (bw_nonneg L β _ _ _)]
  rfl

theorem vb_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (K : ℝ≥0∞) (hK : K ≠ ⊤) (h : ∀ A, g A ≤ K) :
    volumeBiased L β g < ⊤ := by
  have := isProbabilityMeasure_rootedLaw hβ
  rw [← lintegral_fst_rootedLaw hβ g]
  refine lt_of_le_of_lt (lintegral_mono fun p => h p.1) ?_
  simp [hK.lt_top]

end Auxiliary257

theorem common_boundary_weight_form_of_inputs
    (h_contact_operator_boundary_form : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
      (β : ℝ≥0∞) < criticalIntensity L → ∀ (θ : UnitAddTorus (Fin 6))
      (f : Set (Fin 6 → ℤ) → ℂ),
      (∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A) →
      volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ →
      let G := flowG L β
      let χ := chiReal L β
      let kernel (A B : Finset (Fin 6 → ℤ)) :=
        ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
          ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
            ENNReal.ofReal (attachWeight L B v)
      let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
        ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
      let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
        (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
      let 𝓑 := finLift fun A =>
        volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
      let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
        1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
      let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
        conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
      let diff (A : Set (Fin 6 → ℤ)) :=
        conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
      let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
        (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
      let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
          (ω : Bond → Bool) (B : clustersOff A ω) :=
        (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
          ((mergeRate L A B).toReal : ℂ) * g B
      (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
      (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
        ∀ A : Finset (Fin 6 → ℤ),
          (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
          Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
      (∀ A : Finset (Fin 6 → ℤ),
        Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
      Integrable (weighted diff) (percolationMeasure L β) ∧
      Integrable integrand (boundaryMeasure L β) ∧
      (volumeBiasedComplex L β (fun _ A => diff A) =
        ∫ q, integrand q ∂boundaryMeasure L β) ∧
      boundaryMass L β =
        ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : IsCovariant θ f)
    (hb : ∃ c : ℝ, ∀ A, ‖f A‖ ≤ c) (m : ℝ) (hm : 1 ≤ m) :
        let κ := boundaryOverlapWeight L β
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let diff (A : Set (Fin 6 → ℤ)) := conj (f A) *
          (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let middle := volumeBiased L β (fun A => κ A * (‖f A‖₊ : ℝ≥0∞) ^ 2)
        let supNorm := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)
        Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * diff (cluster ω 0))
          (percolationMeasure L β) ∧ middle < ⊤ ∧
        (clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)).re ≤
          middle.toReal ∧
        middle ≤ volumeBiased L β (fun A => κ A ^ m) ^ (1/m) * supNorm ^ (2/m) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1-1/m) := by
  intro κ 𝓑 diff middle supNorm
  obtain ⟨c, hc⟩ := hb
  have hcov : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      Auxiliary257.fFin f ((· + z) '' A) = mFourier z θ * Auxiliary257.fFin f A := Auxiliary257.fFin_cov hf
  have hc' : ∀ A, ‖Auxiliary257.fFin f A‖ ≤ c := fun A => (Auxiliary257.norm_fFin_le f A).trans (hc A)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc ∅)
  have hf2 : volumeBiased L β (fun A => (‖Auxiliary257.fFin f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    refine Auxiliary257.vb_lt_top hβ _ (ENNReal.ofReal c ^ 2) (by simp) fun A => ?_
    gcongr
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hc' A))
  have hcore := h_contact_operator_boundary_form L hL β hβ θ (Auxiliary257.fFin f) hcov hf2
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := hcore
  beta_reduce at h4 h5 h6
  rw [Auxiliary257.block_eq L β θ (Auxiliary257.fFin f) hcov] at h4 h6
  have hT2 := Auxiliary257.contactOperator_fFin L β f
  have hT2' : contactOperator L β (contactOperator L β f) =
      contactOperator L β (contactOperator L β (Auxiliary257.fFin f)) := by rw [hT2]
  have hB := Auxiliary257.markedBlock_fFin L β (fun _ _ _ _ => 1) f
  rw [← hT2', ← hB] at h4 h6
  -- finiteness of the boundary mass, from the constant test function at frequency zero
  have hone := h_contact_operator_boundary_form L hL β hβ 0 (fun _ => (1 : ℂ))
    (fun z A => by simp [mFourier])
    (Auxiliary257.vb_lt_top hβ _ 1 ENNReal.one_ne_top fun A => by simp)
  obtain ⟨-, -, -, -, h5one, -, -⟩ := hone
  beta_reduce at h5one
  have hmass : ∫⁻ q, overlapFactor L β q ∂boundaryMeasure L β ≠ ⊤ := by
    have := h5one.2
    simp only [HasFiniteIntegral, Auxiliary257.enorm_integrand_one] at this
    exact this.ne
  -- the middle term as a boundary integral
  have hg : ∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
      (‖Auxiliary257.fFin f (x +ᵥ A)‖₊ : ℝ≥0∞) ^ 2 = (‖Auxiliary257.fFin f A‖₊ : ℝ≥0∞) ^ 2 := by
    intro A x
    rw [Auxiliary257.fFin_vadd hf, nnNorm_mul]
    have : ‖mFourier x θ‖₊ = 1 := by
      rw [← NNReal.coe_inj]; simpa using Auxiliary257.norm_mFourier_eq_one θ x
    simp [this]
  have hmid : middle = ∫⁻ q, (‖Auxiliary257.fFin f q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q
      ∂boundaryMeasure L β := by
    rw [← volumeBiased_boundaryOverlapWeight_mul hβ (fun A => (‖Auxiliary257.fFin f A‖₊ : ℝ≥0∞) ^ 2) hg]
    refine Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_
    simp only [κ, Auxiliary257.fFin_of_finite hA]
  have hmidfin : middle < ⊤ := by
    rw [hmid]
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_) (b := ∫⁻ q, ENNReal.ofReal c ^ 2 *
      overlapFactor L β q ∂boundaryMeasure L β) ?_
    · gcongr
      exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hc' _))
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_lt_top (by simp) hmass.lt_top
  refine ⟨?_, hmidfin, ?_, ?_⟩
  · refine h4.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact Auxiliary257.enc_mul_eq fun h => by simp only [diff, 𝓑, Auxiliary257.fFin_of_finite h]
  · have hX : ∫⁻ q, (‖Auxiliary257.fFin f q.2.1‖₊ : ℝ≥0∞) ^ 2 * overlapFactor L β q
        ∂boundaryMeasure L β ≠ ⊤ := by rw [← hmid]; exact hmidfin.ne
    have hre := Auxiliary257.re_integral_le L β (Auxiliary257.fFin f) h5 hX
    rw [← hmid] at hre
    refine le_trans (le_of_eq ?_) hre
    rw [← h6]
    congr 1
    unfold clusterInner volumeBiasedComplex
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact Auxiliary257.enc_mul_eq fun h => by simp only [𝓑, Auxiliary257.fFin_of_finite h]
  · exact Auxiliary257.holder_part hβ κ f m hm

end Z6

end
