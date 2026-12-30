module

public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
import Mathlib.Probability.Independence.InfinitePi

/-!
# Definitions of Sections 4 and 5 (energy, envelopes, contacts)

Section 4 has no definition nodes.

## Conventions (as in `Z6.Defs.Sec2` and `Z6.Defs.Sec3`)

* An earlier susceptibility `y` (or `z`) enters through its intensity `βy ≤ β`, with `χ(βy) = y`,
so that no inverse function is chosen; quantities without a subscript are at the terminal
intensity `β`.
* Nonnegative tests and kernels are `ℝ≥0∞`-valued (every sum is then defined); signed quantities
are real.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Pointwise

namespace Z6

/-! ### `sec:concentration#weak-norms` -/

/-- A superscript `y` is the same norm at the earlier intensity `βy` (the scale `ξ_y`).
The weak norm is the normed quantity `N_p` of the profile, not the quasi-norm `K_p`. -/
noncomputable def latticeWeakNorm (L : ℕ) (β : ℝ≥0) (p : ℝ) (f : (Fin 6 → ℤ) → ℝ) : ℝ≥0∞ :=
  weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count) p
    (fun x => corrLength L β ^ 6 * f x)

/-! ### `sec:concentration#tested-functionals` -/

/-- The tested cluster sum `H_g(C, w) = ∑_(v ∈ C) g(v - w)` of a test `g ≥ 0` on a rooted shape `(C,
w)`. -/
noncomputable def testedSum (g : (Fin 6 → ℤ) → ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    ℝ≥0∞ :=
  ∑' v : C, g ((v : Fin 6 → ℤ) - w)

/-- The exploration rate `Υ_y(C, w; g) = ∑_(i ∉ C) J_C(i) ∑_v τ_y^C(i, v) g(v - w)` of a finite
cluster `C`, with `τ_y^C` the two-point function off `C` at the earlier intensity `βy`; lifted to
sets of sites by `finLift`. -/
noncomputable def explorationRate (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  finLift (fun C : Finset (Fin 6 → ℤ) =>
    ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      ∑' v, twoPointOff L βy C i v * g (v - w)) C

/-- The normalized exploration rate `R_y(g) = (ξ⁶/χ³) Υ_y(g)`, with `ξ`, `χ` at the terminal intensity
`β` and `Υ_y` at the earlier intensity `βy`. -/
noncomputable def explorationRateNorm (L : ℕ) (βy β : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 * explorationRate L βy g C w

/-! ### `ana:two-source-norms#two-source-rows` -/

/-- The row functional `R_u^(i)(g) = ξ⁶ χ⁻² ∑_(a,x) J_C(a) ρ_(u,i)^C(a, x) g(x - w)` of a row family
`ρ` (the row `ρ C` of each finite cluster `C`) at the rooted shape `(C, w)`.
The rows `ρ_(u,0)^C`, `ρ_(u,1)^C`, `ρ_(u,err)^C` come from splitting the sources of
`ana:positive-source` proportionally between the majorants `C H_y⁴ q_y^(0)`, `C H_y⁴ q_y^(1)` and
`e_y`; the constant and the error kernel `e_y` are not canonical, so the rows are an argument here
(statements quantify over the split). -/
noncomputable def sourceRowRate (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  finLift (fun C : Finset (Fin 6 → ℤ) =>
    ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
      ∑' a, ∑' x, ENNReal.ofReal (attachWeight L C a) * ρ C a x * g (x - w)) C

/-- The exponents `a₀ = 1`, `a₁ = 1/2` of the two good rows.

ana:two-source-norms -/
noncomputable def twoSourceExponent (i : Fin 2) : ℝ :=
  ![1, 1 / 2] i

/-- The heights `h₀ = 1`, `h₁ = λ^(7/100)` of the two good rows.

ana:two-source-norms -/
noncomputable def twoSourceHeight (L : ℕ) (β : ℝ≥0) (i : Fin 2) : ℝ :=
  ![1, flowLambda L β ^ (7 / 100 : ℝ)] i

/-! ### `ana:kappa-form#kappa-def` -/

/-- The translates `A + x` of a set of sites: the shape of `A`.

Auxiliary for: ana:kappa-form#kappa-def -/
def translationClass (A : Set (Fin 6 → ℤ)) : Set (Set (Fin 6 → ℤ)) :=
  Set.range fun x : Fin 6 → ℤ => x +ᵥ A

/-- The boundary overlap weight `κ(A) ≥ 0`, the density of the `A`-marginal of `(1 - e^(-β W(C, A ∩
A'))) 𝓜` with respect to the volume-biased law `Ê`: the `𝓜`-mass of the shape of `A` divided by
its `Ê`-mass, so that `Ê[κ g] = 𝓜[g(A)(1 - e^(-β W(C, A ∩ A')))]` for every translation-invariant
test `g ≥ 0`.
The tests `g` are translation-invariant (functions of the shape; the `Ê`-law lives on the root
cluster, which contains the origin, while `𝓜` places `A` anywhere), and `κ` is determined `Ê`-almost
everywhere; this explicit density is the paper's `κ` on the support of `Ê`. -/
noncomputable def boundaryOverlapWeight (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (∫⁻ q, (translationClass A).indicator 1 q.2.1 *
      ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
        (mergeRate L (q.1 : Set (Fin 6 → ℤ)) (q.2.1 ∩ q.2.2)).toReal))) ∂boundaryMeasure L β) /
    volumeBiased L β ((translationClass A).indicator 1)

/-- The overlap factor `1 - e^(-β W(C, A ∩ A'))` of a triple `(C, A, A')`.

Auxiliary for: ana:kappa-form#kappa-def -/
noncomputable def overlapFactor (L : ℕ) (β : ℝ≥0)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
    (mergeRate L (q.1 : Set (Fin 6 → ℤ)) (q.2.1 ∩ q.2.2)).toReal)))

theorem boundaryOverlapWeight_eq (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) :
    boundaryOverlapWeight L β A =
      (∫⁻ q, (translationClass A).indicator 1 q.2.1 * overlapFactor L β q
          ∂boundaryMeasure L β) /
        volumeBiased L β ((translationClass A).indicator 1) :=
  rfl

theorem translationClass_vadd (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    translationClass (x +ᵥ A) = translationClass A := by
  ext K
  simp only [translationClass, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y + x, (vadd_vadd y x A).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y - x, by rw [vadd_vadd, sub_add_cancel]⟩

theorem mem_translationClass_self (A : Set (Fin 6 → ℤ)) : A ∈ translationClass A :=
  ⟨0, zero_vadd _ _⟩

theorem translationClass_eq_of_mem {A K : Set (Fin 6 → ℤ)} (h : K ∈ translationClass A) :
    translationClass K = translationClass A := by
  obtain ⟨y, rfl⟩ := h
  exact translationClass_vadd y A

theorem mem_translationClass_comm {A K : Set (Fin 6 → ℤ)} :
    K ∈ translationClass A ↔ A ∈ translationClass K := by
  constructor <;> intro h <;> rw [translationClass_eq_of_mem h] <;>
    exact mem_translationClass_self _

theorem mem_translationClass_vadd_iff (x : Fin 6 → ℤ) {A K : Set (Fin 6 → ℤ)} :
    x +ᵥ A ∈ translationClass K ↔ A ∈ translationClass K := by
  rw [mem_translationClass_comm, translationClass_vadd, mem_translationClass_comm]

theorem eq_of_mem_translationClass {R : Type*} {g : Set (Fin 6 → ℤ) → R}
    (hg : ∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ), g (x +ᵥ A) = g A)
    {A K : Set (Fin 6 → ℤ)} (h : K ∈ translationClass A) : g K = g A := by
  obtain ⟨y, rfl⟩ := h
  exact hg A y

/-- The indicator of a shape is a translation-invariant test. -/
theorem indicator_translationClass_vadd (K A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    (translationClass K).indicator (1 : Set (Fin 6 → ℤ) → ℝ≥0∞) (x +ᵥ A) =
      (translationClass K).indicator 1 A := by
  classical
  simp only [Set.indicator_apply, mem_translationClass_vadd_iff, Pi.one_apply]

/-- `Ê F = ∑_A P(K_0 = A) |A| F(A) / χ`, the sum over finite sets, below `β_c`. -/
theorem volumeBiased_eq_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β F =
      (∑' A : Finset (Fin 6 → ℤ), percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * F A)) / susceptibility L β := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hβ fun K => (K.encard : ℝ≥0∞) * F K]

theorem volumeBiased_const_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun K => c * F K) = c * volumeBiased L β F := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, ← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun _ => by ring

/-- The `𝓜`-integral is a sum over triples, with coefficients that vanish unless `A` is a
cluster off `C` with positive probability. -/
theorem exists_boundaryMeasure_coeff (L : ℕ) (β : ℝ≥0) :
    ∃ c : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ q, c q ≠ 0 → percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} ≠ 0) ∧
      ∀ F : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) → ℝ≥0∞,
        ∫⁻ q, F q ∂boundaryMeasure L β = ∑' q, c q * F q := by
  refine ⟨fun q => percolationMeasure L β {ω | cluster ω 0 = (q.1 : Set (Fin 6 → ℤ))} /
        (q.1.card : ℝ≥0∞) *
      (percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} *
        ((q.2.1.encard : ℝ≥0∞) * mergeRate L q.1 q.2.1)) *
      (percolationMeasure L β {ω | q.2.2 ∈ clustersOff q.1 ω} *
        ((q.2.2.encard : ℝ≥0∞) * mergeRate L q.1 q.2.2)) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3), fun q hq h => hq ?_, fun F => ?_⟩
  · simp [h]
  · rw [boundaryMeasure, lintegral_sum_measure]
    refine tsum_congr fun q => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem susceptibility_ne_zero (L : ℕ) (β : ℝ≥0) : susceptibility L β ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (one_le_susceptibility L β)).ne'

/-- The `Ê`-mass of a shape is finite below `β_c`. -/
theorem volumeBiased_indicator_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (K : Set (Fin 6 → ℤ)) : volumeBiased L β ((translationClass K).indicator 1) ≠ ⊤ := by
  refine ENNReal.div_ne_top (ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne ?_)
    (susceptibility_ne_zero L β)
  refine lintegral_mono fun ω => ?_
  refine mul_le_of_le_one_right' ?_
  unfold Set.indicator
  split_ifs <;> simp

/-- **Characterization of `κ`, given absolute continuity.** If every shape carrying `𝓜`-mass has
positive `Ê`-mass, then `Ê[κ g] = 𝓜[g(A)(1 - e^(-β W(C, A ∩ A')))]` for every
translation-invariant test `g ≥ 0`. -/
theorem volumeBiased_boundaryOverlapWeight_mul_of_absCont {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (habs : ∀ q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ),
      percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} ≠ 0 →
        volumeBiased L β ((translationClass q.2.1).indicator 1) ≠ 0)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ), g (x +ᵥ A) = g A) :
    volumeBiased L β (fun K => boundaryOverlapWeight L β K * g K) =
      ∫⁻ q, g q.2.1 * overlapFactor L β q ∂boundaryMeasure L β := by
  obtain ⟨c, hc0, hc⟩ := exists_boundaryMeasure_coeff L β
  set χ := susceptibility L β with hχ
  have hχ0 : χ ≠ 0 := susceptibility_ne_zero L β
  have hχT : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  set p : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun B =>
    percolationMeasure L β {ω | cluster ω 0 = (B : Set (Fin 6 → ℤ))} with hp
  set D : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun K =>
    volumeBiased L β ((translationClass K).indicator 1) with hD
  have hDS : ∀ K, D K * χ = ∑' B : Finset (Fin 6 → ℤ),
      p B * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * (translationClass K).indicator 1 B) := by
    intro K
    simp only [hD, volumeBiased_eq_tsum hβ]
    exact ENNReal.div_mul_cancel hχ0 hχT
  have hκ : ∀ B : Set (Fin 6 → ℤ), boundaryOverlapWeight L β B =
      (∑' q, c q * ((translationClass B).indicator 1 q.2.1 * overlapFactor L β q)) / D B := by
    intro B
    rw [boundaryOverlapWeight_eq, hc]
  rw [volumeBiased_eq_tsum hβ, hc]
  have hL : ∀ B : Finset (Fin 6 → ℤ),
      p B * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        (boundaryOverlapWeight L β B * g B)) * χ⁻¹ =
      ∑' q, p B * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * g B * c q *
        (translationClass (B : Set (Fin 6 → ℤ))).indicator 1 q.2.1 * overlapFactor L β q *
          (D B)⁻¹ * χ⁻¹ := by
    intro B
    rw [hκ, div_eq_mul_inv]
    simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun q => by ring
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_congr hL, tsum_comm]
  refine tsum_congr fun q => ?_
  by_cases hcq : c q = 0
  · simp [hcq]
  have hD0 : D q.2.1 ≠ 0 := habs q (hc0 q hcq)
  have hDT : D q.2.1 ≠ ⊤ := volumeBiased_indicator_ne_top hβ q.2.1
  have hpt : ∀ B : Finset (Fin 6 → ℤ),
      p B * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * g B * c q *
        (translationClass (B : Set (Fin 6 → ℤ))).indicator 1 q.2.1 * overlapFactor L β q *
          (D B)⁻¹ * χ⁻¹ =
      p B * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          (translationClass q.2.1).indicator 1 (B : Set (Fin 6 → ℤ))) *
        (g q.2.1 * c q * overlapFactor L β q * (D q.2.1)⁻¹ * χ⁻¹) := by
    intro B
    by_cases hB : q.2.1 ∈ translationClass (B : Set (Fin 6 → ℤ))
    · have hB' : (B : Set (Fin 6 → ℤ)) ∈ translationClass q.2.1 := mem_translationClass_comm.1 hB
      have hgB : g B = g q.2.1 := eq_of_mem_translationClass hg hB'
      have hDB : D B = D q.2.1 := by simp only [hD, translationClass_eq_of_mem hB']
      rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB', hgB, hDB]
      simp only [Pi.one_apply]
      ring
    · have hB' : (B : Set (Fin 6 → ℤ)) ∉ translationClass q.2.1 :=
        fun h => hB (mem_translationClass_comm.1 h)
      rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB']
      simp
  rw [tsum_congr hpt, ENNReal.tsum_mul_right, ← hDS]
  calc D q.2.1 * χ * (g q.2.1 * c q * overlapFactor L β q * (D q.2.1)⁻¹ * χ⁻¹)
      = (D q.2.1 * (D q.2.1)⁻¹) * (χ * χ⁻¹) * (c q * (g q.2.1 * overlapFactor L β q)) := by ring
    _ = c q * (g q.2.1 * overlapFactor L β q) := by
      rw [ENNReal.mul_inv_cancel hD0 hDT, ENNReal.mul_inv_cancel hχ0 hχT, one_mul, one_mul]

/-! #### Absolute continuity: the shapes carrying `𝓜`-mass have positive `Ê`-mass -/

/-- Closing bonds only lowers the configuration. -/
private theorem closeAt_le_self (C : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : closeAt C ω ≤ ω := by
  classical
  intro e
  unfold closeAt
  split_ifs
  · exact Bool.false_le _
  · exact le_rfl

/-- The cluster off `C` of a root outside `C` avoids `C`. -/
private theorem notMem_of_mem_cluster_closeAt {C : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {x y : Fin 6 → ℤ} (hx : x ∉ C) (hy : y ∈ cluster (closeAt C ω) x) : y ∉ C := by
  classical
  rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨b, -, hne, hb⟩
  · exact hx
  · intro hyC
    unfold closeAt at hb
    rw [ite_eq_left ⟨y, hyC, Sym2.mem_mk_right b y⟩] at hb
    exact Bool.false_ne_true hb

/-- If the cluster off `C` of `a` is `A`, which avoids `C`, and every bond between `A` and `C`
is closed, then `A` is the cluster of `a`. -/
private theorem cluster_eq_of_closeAt {C : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {a : Fin 6 → ℤ} {A : Set (Fin 6 → ℤ)} (hA : cluster (closeAt C ω) a = A)
    (hAC : ∀ y ∈ A, y ∉ C)
    (hcl : ∀ e : Bond, (∃ u ∈ A, ∃ v ∈ C, e.1 = s(u, v)) → ω e = false) :
    cluster ω a = A := by
  classical
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · change Relation.ReflTransGen _ a y at hy
    induction hy with
    | refl => rw [← hA]; exact mem_cluster_self _ a
    | @tail b c _ hbc ih =>
      obtain ⟨hne, hbc⟩ := hbc
      by_cases hc : c ∈ C
      · have h := hcl ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ ⟨b, ih, c, hc, rfl⟩
        rw [h] at hbc
        exact absurd hbc Bool.false_ne_true
      · have hb : b ∉ C := hAC b ih
        have hopen : closeAt C ω ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
          unfold closeAt
          rw [ite_eq_right]
          · exact hbc
          · rintro ⟨x, hx, hxe⟩
            rcases Sym2.mem_iff.1 hxe with rfl | rfl
            exacts [hb hx, hc hx]
        rw [← hA] at ih ⊢
        exact Relation.ReflTransGen.tail ih ⟨hne, hopen⟩
  · rw [← hA]
    intro y hy
    exact isUpperSet_connection a y (closeAt_le_self C ω) hy

/-- Translation invariance: `P(K_a = A) ≤ P(K_0 = A - a)`. -/
private theorem measure_cluster_eq_le_vadd (L : ℕ) (β : ℝ≥0) (a : Fin 6 → ℤ)
    (A : Set (Fin 6 → ℤ)) :
    percolationMeasure L β {ω | cluster ω a = A} ≤
      percolationMeasure L β {ω | cluster ω 0 = (-a) +ᵥ A} := by
  rw [← (measurePreserving_shiftConfig L β (-a)).measure_preimage
    (measurableSet_cluster_eq 0 _).nullMeasurableSet]
  refine measure_mono fun ω hω => ?_
  change cluster ω a = A at hω
  change cluster (shiftConfig (-a) ω) 0 = (-a) +ᵥ A
  have h := cluster_shiftConfig (-a) ω a
  rw [add_neg_cancel, hω] at h
  rw [h]
  ext z
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm _ _⟩

/-- Below `β_c` every cluster is finite almost surely. -/
private theorem measure_encard_cluster_eq_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin 6 → ℤ) :
    percolationMeasure L β {ω | ((cluster ω a).encard : ℝ≥0∞) = ⊤} = 0 := by
  have h0 : percolationMeasure L β {ω | ((cluster ω 0).encard : ℝ≥0∞) = ⊤} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_encard_cluster_ne_top hβ))
    exact fun h => h hω
  rw [← (measurePreserving_shiftConfig L β (-a)).measure_preimage
    (measurableSet_eq_fun measurable_encard_cluster measurable_const).nullMeasurableSet] at h0
  refine measure_mono_null (fun ω hω => ?_) h0
  change ((cluster (shiftConfig (-a) ω) 0).encard : ℝ≥0∞) = ⊤
  have h := cluster_shiftConfig (-a) ω a
  rw [add_neg_cancel] at h
  rw [h, (add_left_injective (-a)).encard_image]
  exact hω

/-- **Absolute continuity of the shapes of `𝓜`.** Below `β_c`, if `A` is a cluster off `C` with
positive probability, then the shape of `A` has positive `Ê`-mass (finite energy: `A` is finite,
closing the finitely many bonds between `A` and `C` is independent of the cluster off `C`, and
the root cluster is a translate of `A` with positive probability). -/
theorem volumeBiased_translationClass_ne_zero_of_clustersOff {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :
    percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} ≠ 0 →
      volumeBiased L β ((translationClass q.2.1).indicator 1) ≠ 0 := by
  classical
  obtain ⟨C, A, -⟩ := q
  intro hq
  dsimp only at hq ⊢
  obtain ⟨ω₀, x₀, hx₀C, hA₀⟩ := nonempty_of_measure_ne_zero hq
  have hAC : ∀ y ∈ A, y ∉ C := fun y hy => notMem_of_mem_cluster_closeAt hx₀C (hA₀ ▸ hy)
  have ha : x₀ ∈ A := hA₀ ▸ mem_cluster_self _ x₀
  -- the event lies in `E₁ = ⟨the cluster off C of x₀ is A⟩`
  have hsub1 : {ω | A ∈ clustersOff C ω} ⊆ {ω | cluster (closeAt C ω) x₀ = A} := by
    rintro ω ⟨x, -, hx⟩
    change cluster (closeAt C ω) x₀ = A
    rw [hx] at ha ⊢
    exact cluster_eq_of_mem ha
  -- `A` is finite
  have hfin : A.Finite := by
    by_contra hinf
    apply hq
    refine measure_mono_null (fun ω hω => ?_) (measure_encard_cluster_eq_top hβ x₀)
    have h1 : cluster (closeAt C ω) x₀ = A := hsub1 hω
    have h2 : A ⊆ cluster ω x₀ := by
      rw [← h1]
      intro y hy
      exact isUpperSet_connection x₀ y (closeAt_le_self C ω) hy
    change ((cluster ω x₀).encard : ℝ≥0∞) = ⊤
    rw [Set.encard_eq_top_iff.2 (Set.Infinite.mono h2 hinf)]
    rfl
  -- the bonds between `A` and `C`
  set S : Set Bond := Subtype.val ⁻¹'
    ((fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => s(p.1, p.2)) '' (A ×ˢ (C : Set (Fin 6 → ℤ))))
    with hS
  have hSfin : S.Finite :=
    ((hfin.prod C.finite_toSet).image _).preimage Subtype.val_injective.injOn
  set T : Set Bond := {e | ∃ c ∈ C, c ∈ e.1} with hT
  have hST : ∀ e ∈ S, e ∈ T := by
    rintro e ⟨⟨u, v⟩, ⟨-, hv⟩, he⟩
    refine ⟨v, hv, ?_⟩
    rw [← he]
    exact Sym2.mem_mk_right u v
  -- independence of the bonds touching `C` and the others
  let m : Bond → MeasurableSpace (Bond → Bool) := fun e =>
    MeasurableSpace.comap (fun ω : Bond → Bool => ω e) inferInstance
  have hiI : ProbabilityTheory.iIndep m (percolationMeasure L β) :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).1
      (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id)
  have hI := ProbabilityTheory.indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le) hiI
    (S := Tᶜ) (T := T) disjoint_compl_left
  set E₁ := {ω : Bond → Bool | cluster (closeAt C ω) x₀ = A} with hE₁def
  set E₂ := Set.pi (hSfin.toFinset : Set Bond) fun _ => ({false} : Set Bool) with hE₂def
  have hE₁ : MeasurableSet[⨆ e ∈ Tᶜ, m e] E₁ := by
    have hmeas : Measurable[⨆ e ∈ Tᶜ, m e] (closeAt C) := by
      refine @Measurable.of_eval (Bond → Bool) Bond (fun _ => Bool) (⨆ e ∈ Tᶜ, m e) _
        (closeAt C) fun e => ?_
      by_cases he : e ∈ T
      · have : (fun ω => closeAt C ω e) = fun _ => false := by
          funext ω
          unfold closeAt
          exact ite_eq_left he
        rw [this]
        exact measurable_const
      · have : (fun ω => closeAt C ω e) = fun ω => ω e := by
          funext ω
          unfold closeAt
          exact ite_eq_right he
        rw [this]
        exact Measurable.mono (comap_measurable _)
          (le_iSup₂ (f := fun e (_ : e ∈ Tᶜ) => m e) e he) le_rfl
    exact hmeas (measurableSet_cluster_eq x₀ A)
  have hE₂ : MeasurableSet[⨆ e ∈ T, m e] E₂ := by
    rw [hE₂def, Set.pi_def]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun e he => ?_
    exact (le_iSup₂ (f := fun e (_ : e ∈ T) => m e) e
      (hST e (hSfin.mem_toFinset.1 he))) _ ⟨{false}, measurableSet_singleton _, rfl⟩
  have hprod : percolationMeasure L β (E₁ ∩ E₂) =
      percolationMeasure L β E₁ * percolationMeasure L β E₂ :=
    (ProbabilityTheory.Indep_iff _ _ _).1 hI _ _ hE₁ hE₂
  have hE₂0 : percolationMeasure L β E₂ ≠ 0 := by
    rw [hE₂def, percolationMeasure, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    refine Finset.prod_ne_zero_iff.2 fun e _ => ?_
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) rfl]
    rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    exact (sub_sub_cancel _ _).trans_ne (Real.exp_pos _).ne'
  -- `P(K_(x₀) = A) > 0`
  have hpos : percolationMeasure L β {ω | cluster ω x₀ = A} ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := E₁ ∩ E₂) ?_))
    · rw [hprod]
      exact ENNReal.mul_pos (fun h => hq (measure_mono_null hsub1 h)) hE₂0
    · rintro ω ⟨h1, h2⟩
      refine cluster_eq_of_closeAt h1 hAC fun e ⟨u, hu, v, hv, he⟩ => ?_
      have hS' : e ∈ S := ⟨(u, v), ⟨hu, hv⟩, he.symm⟩
      exact h2 e (hSfin.mem_toFinset.2 hS')
  -- translate to the origin
  have hpos' : percolationMeasure L β {ω | cluster ω 0 = (-x₀) +ᵥ A} ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_cluster_eq_le_vadd L β x₀ A)).ne'
  have hA'fin : ((-x₀) +ᵥ A).Finite := hfin.vadd_set
  have hmem : (-x₀) +ᵥ A ∈ translationClass A := ⟨-x₀, rfl⟩
  have hA'0 : ((-x₀) +ᵥ A).encard ≠ 0 :=
    Set.encard_ne_zero.2 ⟨-x₀ + x₀, Set.vadd_mem_vadd_set ha⟩
  rw [volumeBiased_eq_tsum hβ]
  refine ENNReal.div_ne_zero.2 ⟨?_, (susceptibility_lt_top hβ).ne⟩
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum _ hA'fin.toFinset))
  simp only [Set.Finite.coe_toFinset, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  exact ENNReal.mul_pos hpos' (by exact_mod_cast hA'0)

/-- **Characterization of `κ`.** Below `β_c`, `Ê[κ g] = 𝓜[g(A)(1 - e^(-β W(C, A ∩ A')))]` for
every translation-invariant test `g ≥ 0`. -/
theorem volumeBiased_boundaryOverlapWeight_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ), g (x +ᵥ A) = g A) :
    volumeBiased L β (fun K => boundaryOverlapWeight L β K * g K) =
      ∫⁻ q, g q.2.1 * overlapFactor L β q ∂boundaryMeasure L β :=
  volumeBiased_boundaryOverlapWeight_mul_of_absCont hβ
    (volumeBiased_translationClass_ne_zero_of_clustersOff hβ) g hg

/-! ### `ana:last-visit#loss-functions` -/

/-- The contact loss `ℓ_(m,A)(C) = ∑_v J_A(v) [𝔼^A|K_v|^m - 𝔼^(A ∪ C)|K_v|^m]` of a seed `A` and a
disjoint cluster `C`. -/
noncomputable def contactLossNum (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset (Fin 6 → ℤ)) : ℝ :=
  ∑' v, attachWeight L A v * ((offMoment L β A m v).toReal - (offMoment L β (A ∪ C) m v).toReal)

/-- The normalized contact loss `L_m(A, C) = ℓ_(m,A)(C)/(G χ ζ^(m-1) |A|)`. -/
noncomputable def contactLoss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset (Fin 6 → ℤ)) : ℝ :=
  contactLossNum L β m A C /
    (flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card)

/-! ### `sec:contacts#attachment-row` -/

/-- sec:contacts -/
noncomputable def attachRateSum (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) : ℝ :=
  1 + attachRate L β 1 A + attachRate L β 2 A

/-- The conditional attachment row `(R_A f)(A) = (G χ |A|)⁻¹ 𝔼^A ∑_C |C| W(A, C) f(A, C)` of a
nonnegative function `f` of a joining pair, `C` over the clusters off the finite cluster `A`,
lifted to sets of sites by `finLift` so that `Ê R_A f` is `volumeBiased L β (attachmentRow L β
f)`. -/
noncomputable def attachmentRow (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : Set (Fin 6 → ℤ) → ℝ≥0∞ :=
  finLift fun A =>
    (∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C
      ∂percolationMeasure L β) /
      ENNReal.ofReal (flowG L β * chiReal L β * A.card)

/-- The attachment row at a finite cluster, as in the paper. -/
theorem attachmentRow_coe (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) :
    attachmentRow L β f A =
      (∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C
        ∂percolationMeasure L β) /
        ENNReal.ofReal (flowG L β * chiReal L β * A.card) :=
  finLift_coe _ A

end Z6

end
