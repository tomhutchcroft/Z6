module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Spectral measure and support

Finite-dimensional compressions give measures matching any finite list of moments.
Compactness gives a measure matching all moments, and an even-moment bound controls its tails.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

universe u

namespace Z6

private theorem finite_dimensional_spectral_moments {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] E) (hT : T.toLinearMap.IsSymmetric) (v : E) (R : ℝ)
    (hTnorm : ∀ x, ‖T x‖ ≤ R * ‖x‖) :
    ∃ ν : FiniteMeasure (Set.Icc (-R) R),
      ∀ m : ℕ, (∫ x : Set.Icc (-R) R, (x : ℝ) ^ m ∂(ν : Measure _)) =
        RCLike.re (inner 𝕜 v ((T ^ m) v)) := by
  classical
  let S := Set.Icc (-R) R
  let d := Module.finrank 𝕜 E
  let b := hT.eigenvectorBasis (n := d) rfl
  let eigenvalue := hT.eigenvalues (n := d) rfl
  have heig (i : Fin d) : T (b i) = (eigenvalue i : 𝕜) • b i :=
    hT.apply_eigenvectorBasis rfl i
  have heigenvalue_mem (i : Fin d) : eigenvalue i ∈ S := by
    have h := hTnorm (b i)
    rw [heig, norm_smul, b.orthonormal.norm_eq_one i, mul_one, mul_one, RCLike.norm_ofReal] at h
    exact abs_le.mp h
  let z (i : Fin d) : S := ⟨eigenvalue i, heigenvalue_mem i⟩
  let w (i : Fin d) : ℝ≥0∞ := ENNReal.ofReal (‖inner 𝕜 (b i) v‖ ^ 2)
  let : ∀ i : Fin d, IsFiniteMeasure (w i • Measure.dirac (z i)) :=
    fun i ↦ (Measure.dirac (z i)).smul_finite (by simp [w])
  let ν : FiniteMeasure S := ⟨Measure.sum (fun i ↦ w i • Measure.dirac (z i)), inferInstance⟩
  refine ⟨ν, fun m ↦ ?_⟩
  have hcoord (i : Fin d) :
      inner 𝕜 (b i) ((T ^ m) v) = (eigenvalue i : 𝕜) ^ m * inner 𝕜 (b i) v := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp]
        have hmove : inner 𝕜 (b i) (T ((T ^ m) v)) = inner 𝕜 (T (b i)) ((T ^ m) v) :=
          (hT (b i) ((T ^ m) v)).symm
        rw [hmove, heig, inner_smul_left, RCLike.conj_ofReal, ih, pow_succ', mul_assoc]
  change (∫ x : S, (x : ℝ) ^ m ∂Measure.sum (fun i ↦ w i • Measure.dirac (z i))) = _
  rw [integral_sum_dirac (fun i ↦ by simp [w]), tsum_fintype,
    ← b.sum_inner_mul_inner v ((T ^ m) v), map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [hcoord i, ← inner_conj_symm v (b i), ← mul_left_comm, RCLike.conj_mul]
  simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp [w, z, smul_eq_mul, mul_comm]

private theorem finite_spectral_moments {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (D : E →L[𝕜] E) (hD : IsSelfAdjoint D)
    (F : E) (n : ℕ) :
    ∃ ν : FiniteMeasure (Set.Icc (-‖D‖) ‖D‖),
      ∀ m ≤ n, (∫ x : Set.Icc (-‖D‖) ‖D‖, (x : ℝ) ^ m ∂(ν : Measure _)) =
        RCLike.re (inner 𝕜 F ((D ^ m) F)) := by
  -- Compress to the span of the iterates needed for moments through degree n.
  let K := Submodule.span 𝕜 (Set.range fun j : Fin (n + 1) ↦ (D ^ (j : ℕ)) F)
  let : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hmem (m : ℕ) (hm : m ≤ n) : (D ^ m) F ∈ K :=
    Submodule.subset_span ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
  let v : K := ⟨F, by simpa using hmem 0 (Nat.zero_le n)⟩
  let T : K →L[𝕜] K := K.orthogonalProjectionOnto.comp (D.comp K.subtypeL)
  have hT : T.toLinearMap.IsSymmetric := by
    intro x y
    change inner 𝕜 (K.orthogonalProjectionOnto (D x)) y =
      inner 𝕜 x (K.orthogonalProjectionOnto (D y))
    simpa using hD.isSymmetric (x : E) (y : E)
  have hTnorm (x : K) : ‖T x‖ ≤ ‖D‖ * ‖x‖ :=
    (K.norm_orthogonalProjectionOnto_apply_le (D x)).trans (D.le_opNorm x)
  have hpow (m : ℕ) (hm : m ≤ n) : ((T ^ m) v : E) = (D ^ m) F := by
    induction m with
    | zero => simp [v]
    | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change (K.orthogonalProjectionOnto (D ((T ^ m) v : E)) : E) = D ((D ^ m) F)
        rw [ih (Nat.le_of_succ_le hm)]
        have hx : D ((D ^ m) F) ∈ K := by
          simpa only [pow_succ', mul_apply_eq_comp] using hmem (m + 1) hm
        exact congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hx⟩)
  obtain ⟨ν, hν⟩ := finite_dimensional_spectral_moments T hT v ‖D‖ hTnorm
  refine ⟨ν, fun m hm ↦ (hν m).trans ?_⟩
  exact congrArg (fun x ↦ RCLike.re (inner 𝕜 F x)) (hpow m hm)

private theorem exists_spectral_moments {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (D : E →L[𝕜] E) (hD : IsSelfAdjoint D)
    (F : E) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) ∧
      ∀ m : ℕ, (∫ x, x ^ m ∂μ) = RCLike.re (inner 𝕜 F ((D ^ m) F)) := by
  let S := Set.Icc (-‖D‖) ‖D‖
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let q (m : ℕ) : C(S, ℝ) := ⟨fun x ↦ (x : ℝ) ^ m, continuous_subtype_val.pow m⟩
  let M : ℝ≥0 := ⟨‖F‖ ^ 2, sq_nonneg _⟩
  let A : Set (FiniteMeasure S) := {ν | ν.mass = M}
  have hA : IsCompact A := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace S M
  let B (m : ℕ) : Set (FiniteMeasure S) :=
    {ν | (∫ x, q m x ∂(ν : Measure S)) = RCLike.re (inner 𝕜 F ((D ^ m) F))}
  have hB (m : ℕ) : IsClosed (B m) :=
    isClosed_eq (FiniteMeasure.continuous_integral_continuousMap (q m)) continuous_const
  -- Impose finitely many moment identities at a time in the compact set of fixed-mass measures.
  let C (n : ℕ) := A ∩ ⋂ m ∈ Set.Iic n, B m
  have hC (n : ℕ) : IsClosed (C n) :=
    (isClosed_eq FiniteMeasure.continuous_mass continuous_const).inter
      (isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ hB m)
  have hnonempty (n : ℕ) : (C n).Nonempty := by
    obtain ⟨ν, hν⟩ := finite_spectral_moments D hD F n
    refine ⟨ν, ?_, Set.mem_iInter₂.mpr (fun m hm ↦ hν m hm)⟩
    have hzero := hν 0 (Nat.zero_le n)
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, one_apply_eq_self,
      ← norm_sq_eq_re_inner] at hzero
    change ν.mass = M
    apply NNReal.eq
    change (ν.mass : ℝ) = ‖F‖ ^ 2
    simpa [Measure.real, ← FiniteMeasure.ennreal_mass] using hzero
  have hdecr (n : ℕ) : C (n + 1) ⊆ C n := by
    intro ν hν
    exact ⟨hν.1, Set.mem_iInter₂.mpr fun m hm ↦
      Set.mem_iInter₂.mp hν.2 m (Nat.le_trans hm (Nat.le_succ n))⟩
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hdecr hnonempty (hA.of_isClosed_subset (hC 0) Set.inter_subset_left) hC
  let e : S → ℝ := Subtype.val
  have he : Measurable e := continuous_subtype_val.measurable
  let μ := Measure.map e (ν : Measure S)
  refine ⟨μ, Measure.isFiniteMeasure_map _ _, fun m ↦ ?_, fun m ↦ ?_⟩
  · apply (integrable_map_measure ((continuous_id.pow m).aestronglyMeasurable)
      he.aemeasurable).mpr
    exact (q m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (q m))
  · rw [integral_map (f := fun x : ℝ ↦ x ^ m) he.aemeasurable
      (continuous_id.pow m).aestronglyMeasurable]
    exact Set.mem_iInter₂.mp (Set.mem_iInter.mp hν m).2 m (Set.mem_Iic.mpr le_rfl)

private theorem measure_outside_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hInt : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ)
    {c r : ℝ} (hr : 0 ≤ r)
    (hMom : ∀ m : ℕ, (∫ x, x ^ (2 * m) ∂μ) ≤ (c * r ^ m) ^ 2) :
    μ (Set.Icc (-r) r)ᶜ = 0 := by
  have htail (a : ℝ) (ha : r < a) : μ {x | a ≤ |x|} = 0 := by
    have ha' : 0 < a := hr.trans_lt ha
    -- Markov's inequality for the scaled even powers gives a geometric bound.
    have hbound (m : ℕ) : μ.real {x | a ≤ |x|} ≤ c ^ 2 * ((r / a) ^ 2) ^ m := by
      let f (x : ℝ) := (a ^ (2 * m))⁻¹ * x ^ (2 * m)
      have hf : Integrable f μ := (hInt (2 * m)).const_mul _
      have hann : ∀ x : ℝ, 0 ≤ x ^ (2 * m) := fun x ↦ by rw [pow_mul]; positivity
      have hden : 0 < a ^ (2 * m) := pow_pos ha' _
      have hmeasure := hf.measure_le_integral
        (Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hden.le) (hann x))
        (s := {x | a ≤ |x|}) (fun x hx ↦ by
          change a ≤ |x| at hx
          rw [show f x = x ^ (2 * m) / a ^ (2 * m) by simp [f, div_eq_mul_inv, mul_comm],
            le_div_iff₀ hden, one_mul]
          have hp := pow_le_pow_left₀ ha'.le hx (2 * m)
          rwa [← abs_pow, abs_of_nonneg (hann x)] at hp)
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
      have hf_nonneg (x : ℝ) : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr hden.le) (hann x)
      change μ.real _ ≤ _ at hreal
      rw [ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)] at hreal
      calc
        μ.real {x | a ≤ |x|} ≤ (a ^ (2 * m))⁻¹ * ∫ x, x ^ (2 * m) ∂μ := by
          simpa only [f, integral_const_mul] using hreal
        _ ≤ (a ^ (2 * m))⁻¹ * (c * r ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_left (hMom m) (inv_nonneg.mpr hden.le)
        _ = c ^ 2 * ((r / a) ^ 2) ^ m := by
          simp only [mul_pow, ← pow_mul, Nat.mul_comm m 2, div_eq_mul_inv]
          ring
    have hlim : Tendsto (fun m : ℕ ↦ c ^ 2 * ((r / a) ^ 2) ^ m) atTop (𝓝 0) := by
      have hratio : 0 ≤ r / a := div_nonneg hr ha'.le
      have hratio' : r / a < 1 := (div_lt_one ha').mpr ha
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (r / a))
          (pow_lt_one₀ hratio hratio' (by decide : (2 : ℕ) ≠ 0))).const_mul (c ^ 2)
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    exact le_antisymm (ge_of_tendsto' hlim hbound) ENNReal.toReal_nonneg
  have hsubset : (Set.Icc (-r) r)ᶜ ⊆ ⋃ a : {a : ℚ // r < (a : ℝ)}, {x | (a : ℝ) ≤ |x|} := by
    intro x hx
    have hx' : r < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
    obtain ⟨a, ha, hax⟩ := exists_rat_btwn hx'
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hax.le⟩
  exact measure_mono_null hsubset (measure_iUnion_null fun a ↦ htail a a.prop)

/-- **Spectral measure of a bounded self-adjoint operator, support from moment growth.** For a bounded
self-adjoint `D` on a Hilbert space and a vector `F` there is a finite measure `μ` on `ℝ` (the
spectral measure at `F`) with `⟪F, D^m F⟫ = ∫ x^m dμ` for every `m`; if `‖D^m F‖ ≤ c r^m` for all
`m` (with `r ≥ 0`), then `μ` is supported in `[-r, r]`. -/
theorem spectral_measure_support {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (D : E →L[𝕜] E) (hD : IsSelfAdjoint D) (F : E) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ m : ℕ, inner 𝕜 F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : 𝕜) ∂μ) ∧
      ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
        μ (Set.Icc (-r) r)ᶜ = 0 := by
  obtain ⟨μ, hμ, hInt, hMom⟩ := exists_spectral_moments D hD F
  let : IsFiniteMeasure μ := hμ
  have hsymm (m : ℕ) : ((D ^ m).toLinearMap).IsSymmetric := (hD.pow m).isSymmetric
  refine ⟨μ, hμ, fun m ↦ ?_, fun c r hr hgrowth ↦ ?_⟩
  · rw [integral_ofReal, hMom m]
    exact (hsymm m).coe_re_inner_self_apply F |>.symm
  · refine measure_outside_Icc_eq_zero hInt (c := c) hr (fun m ↦ ?_)
    have hmove : inner 𝕜 F ((D ^ m) ((D ^ m) F)) =
        inner 𝕜 ((D ^ m) F) ((D ^ m) F) := (hsymm m F ((D ^ m) F)).symm
    rw [hMom, two_mul, pow_add, mul_apply_eq_comp, hmove, ← norm_sq_eq_re_inner]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgrowth m) 2

end Z6
