module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TreeGraphBounds
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Shape sums for the compression of the two-frequency marked kernel -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary1208

abbrev Site := Fin 6 → ℤ
abbrev Shape := {A : Finset Site // A.Nonempty}
abbrev Mark := Set Site → ℂ
abbrev Freq := UnitAddTorus (Fin 6)
noncomputable abbrev sq (L : ℕ) (β : ℝ≥0) (g : Mark) :=
  volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)

noncomputable abbrev prob (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ≥0∞ :=
  ((A.val.card : ℝ≥0∞) * percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) /
    susceptibility L β

private theorem sum_shape {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    (f : Finset Site → V) (hf : f ∅ = 0) : (∑' A : Shape, f A.1) = ∑' A : Finset Site, f A := by
  apply tsum_subtype_eq_of_support_subset (f := f) (s := {A | A.Nonempty})
  intro A h
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact (h hf).elim
  · exact hA

variable {L : ℕ} {β : ℝ≥0}

theorem volume_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) : volumeBiased L β F = ∑' A : Shape, prob L β A * F A.1 := by
  let p (A : Finset Site) := ((A.card : ℝ≥0∞) * percolationMeasure L β
    {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β
  change _ = ∑' A : Shape, p A.1 * F A.1
  rw [volumeBiased, Auxiliary93.root_mass_lintegral hβ, sum_shape (fun A => p A * F A) (by simp [p]),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun A => by unfold Auxiliary93.rootedMass Auxiliary93.rootProb p; rw [div_eq_mul_inv]; ac_rfl

theorem prob_total (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A, prob L β A) = 1 := by
  simpa using (volume_sum hβ (fun _ => 1)).symm.trans (Auxiliary265.volumeBiased_one hβ)

theorem prob_ne_top (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Shape) :
    prob L β A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (prob L β) A).trans_eq (prob_total hβ))

theorem sq_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Mark) :
    sq L β g = ∑' A, prob L β A * ‖g A.1‖ₑ ^ 2 :=
  volume_sum hβ _

private theorem complex_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ)
    (hF : (∑' A : Shape, prob L β A * ‖F A.1‖ₑ) < ⊤) :
    volumeBiasedComplex L β (fun _ A => F A) =
      ∑' A : Shape, ((prob L β A).toReal : ℂ) * F A.1 := by
  let W := Auxiliary93.rootedMass L β
  have hχ := Auxiliary265.susceptibility_ne_zero' L β
  have hχ' := (susceptibility_lt_top hβ).ne
  have hp (A : Shape) : prob L β A * susceptibility L β = W A.1 := by
    rw [ENNReal.div_mul_cancel hχ hχ']
    simp only [W, Auxiliary93.rootedMass, Auxiliary93.rootProb, mul_comm]
  have hF' : (∑' A : Finset Site, W A * ‖F A‖ₑ) < ⊤ := by
    rw [← sum_shape (fun A => W A * ‖F A‖ₑ) (by simp [W, Auxiliary93.rootedMass])]
    calc
      _ = (∑' A : Shape, prob L β A * ‖F A.1‖ₑ) * susceptibility L β := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun A => by rw [← hp A]; ac_rfl
      _ < ⊤ := ENNReal.mul_lt_top hF hχ'.lt_top
  rw [(Auxiliary93.weighted_data hβ F hF').2, ← sum_shape
    (fun A => ((W A).toReal : ℂ) * F A) (by simp [W, Auxiliary93.rootedMass]), ← tsum_div_const]
  refine tsum_congr fun A => ?_
  rw [← hp A, ENNReal.toReal_mul, Complex.ofReal_mul, ← chiReal_coe]
  have hn : (chiReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Auxiliary140.chi_pos hβ).ne'
  field_simp

theorem mass_l1 (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark}
    (hg : sq L β g < ⊤) : (∑' A : Shape, prob L β A * ‖g A.1‖ₑ) < ⊤ := by
  have h := Auxiliary93.weighted_schwarz (prob L β) (fun A => ‖g A.1‖ₑ)
  rw [prob_total hβ, one_mul, ← sq_sum hβ] at h
  by_contra! ht
  rw [top_le_iff.mp ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact hg.not_ge h

theorem inner_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    clusterInner L β f g = ∑' A : Shape, ((prob L β A).toReal : ℂ) * (conj (f A.1) * g A.1) := by
  apply complex_sum hβ
  simp_rw [eNorm_mul, Auxiliary140.enorm_conj]
  calc
    _ ≤ ∑' A : Shape, prob L β A * (‖f A.1‖ₑ ^ 2 + ‖g A.1‖ₑ ^ 2) :=
      tsum_le_tsum fun A => mul_le_mul_right (Auxiliary93.norm_prod_le _ _) _
    _ < ⊤ := by
      simp_rw [mul_add, tsum_add, ← sq_sum hβ]
      exact ENNReal.add_lt_top.mpr ⟨hf, hg⟩

noncomputable abbrev clip (n : ℕ) (g : Mark) : Mark :=
  fun A => if ‖g A‖ ≤ n then g A else 0

theorem clip_apply (n : ℕ) (g : Mark) (A : Set Site) :
    clip n g A = if ‖g A‖ ≤ n then g A else 0 := rfl

theorem clip_le (n : ℕ) (g : Mark) (A : Set Site) : ‖clip n g A‖ ≤ ‖g A‖ := by
  unfold clip
  split <;> simp

theorem clip_bound (n : ℕ) (g : Mark) (A : Set Site) : ‖clip n g A‖ ≤ n := by
  unfold clip
  split <;> simp_all

theorem clip_cov {θ : Freq} {g : Mark} (hg : IsCovariant θ g) (n : ℕ) :
    IsCovariant θ (clip n g) := by
  intro A hA z
  simp only [clip, hg A hA z, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul]
  split <;> simp

theorem clip_tendsto (g : Mark) (A : Set Site) :
    Tendsto (fun n => clip n g A) atTop (𝓝 (g A)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖g A‖
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  exact (ite_eq_left (hN.trans (Nat.cast_le.mpr hn))).symm

theorem sq_limit (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℕ → Mark} {g : Mark}
    (hv : ∀ A : Shape, 0 < prob L β A → Tendsto (fun n => v n A.1) atTop (𝓝 (g A.1)))
    {B : ℝ≥0∞} (hB : ∀ n, sq L β (v n) ≤ B) : sq L β g ≤ B := by
  rw [sq_sum hβ, tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  apply le_of_tendsto' (x := atTop) (f := fun n => ∑ A ∈ s, prob L β A * ‖v n A.1‖ₑ ^ 2)
  · apply tendsto_finsetSum
    intro A _
    rcases eq_or_ne (prob L β A) 0 with h | h
    · simp [h]
    · exact ENNReal.Tendsto.const_mul
        (((ENNReal.continuous_pow 2).tendsto _).comp (continuous_eNorm.continuousAt.tendsto.comp
          (hv A (pos_iff_ne_zero.mpr h)))) (Or.inr (prob_ne_top hβ A))
  · intro n
    exact (sum_le_tsum _).trans ((sq_sum hβ (v n)).symm.le.trans (hB n))

theorem clip_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark}
    (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    Tendsto (fun n => clusterInner L β f (clip n g)) atTop (𝓝 (clusterInner L β f g)) := by
  have hclip (n : ℕ) : sq L β (clip n g) < ⊤ := by
    refine lt_of_le_of_lt (Auxiliary265.volumeBiased_mono' fun A => ?_) hg
    apply pow_le_pow_left' _ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (clip_le n g A)
  have hsum (n : ℕ) := inner_sum hβ hf (hclip n)
  simp_rw [hsum, inner_sum hβ hf hg]
  apply tendsto_tsum_of_dominated_convergence (bound := fun A : Shape =>
    (prob L β A).toReal * (‖f A.1‖ * ‖g A.1‖))
  · have hfin : (∑' A : Shape, prob L β A * (‖f A.1‖ₑ * ‖g A.1‖ₑ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun _ => mul_le_mul_right (Auxiliary93.norm_prod_le _ _) _)
      simp_rw [mul_add, tsum_add, ← sq_sum hβ]
      exact (ENNReal.add_lt_top.mpr ⟨hf, hg⟩).ne
    simpa only [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal hfin
  · intro A
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (clip_tendsto g A.1))
  · exact Eventually.of_forall fun n A => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Complex.norm_conj]
      gcongr
      exact clip_le n g A.1

/-- The weighted Schur inequality for a kernel dominated by a symmetric nonnegative kernel. -/
theorem schur {ι : Type*} (p : ι → ℝ≥0∞) (k : ι → ι → ℝ≥0∞)
    (x y : ι → ℂ) (a b : ℝ≥0∞) (hs : ∀ i j, k i j = k j i)
    (hr : ∀ i, ∑' j, p j * k i j ≤ a)
    (hy : ∀ i, 0 < p i → ‖y i‖ₑ ≤ b * ∑' j, p j * k i j * ‖x j‖ₑ) :
    (∑' i, p i * ‖y i‖ₑ ^ 2) ≤ (b * a) ^ 2 * ∑' i, p i * ‖x i‖ₑ ^ 2 := by
  calc
    _ ≤ ∑' i, (b ^ 2 * a) * (∑' j, p i * (p j * k i j * ‖x j‖ₑ ^ 2)) := by
      refine tsum_le_tsum fun i => ?_
      rcases eq_or_ne (p i) 0 with h | h
      · simp [h]
      rw [ENNReal.tsum_mul_left]
      have hrow := (Auxiliary93.weighted_schwarz (fun j => p j * k i j) (fun j => ‖x j‖ₑ)).trans
        (mul_le_mul_left (hr i) _)
      calc
        _ ≤ p i * (b * ∑' j, p j * k i j * ‖x j‖ₑ) ^ 2 :=
          mul_le_mul_right (pow_le_pow_left' (hy i (pos_iff_ne_zero.mpr h)) 2) _
        _ ≤ p i * (b ^ 2 * (a * ∑' j, p j * k i j * ‖x j‖ₑ ^ 2)) := by
          rw [mul_pow]
          gcongr
        _ = _ := by ac_rfl
    _ = (b ^ 2 * a) * ∑' j, (p j * ‖x j‖ₑ ^ 2) * (∑' i, p i * k j i) := by
      rw [ENNReal.tsum_mul_left, tsum_comm]
      congr 1
      refine tsum_congr fun j => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by rw [hs i j]; ac_rfl
    _ ≤ (b ^ 2 * a) * ∑' j, (p j * ‖x j‖ₑ ^ 2) * a := by
      exact mul_le_mul_right (tsum_le_tsum fun j => mul_le_mul_right (hr j) _) _
    _ = _ := by rw [ENNReal.tsum_mul_right, mul_pow]; ring

private noncomputable abbrev kernelWeight (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) : ℝ≥0∞ :=
  Auxiliary93.shapeProb L β (A ∪ C) E * (mergeRate L A E * mergeRate L C E)

private theorem kernel_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset Site) :
    (∑' E : Finset Site, kernelWeight L β A C E) ≠ ⊤ := by
  rw [← Auxiliary93.kernel_expand hβ]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L A) (Auxiliary257.summable_attachWeight L A))
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L C) (Auxiliary257.summable_attachWeight L C))) ?_
  unfold Auxiliary93.kernel
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => mul_le_mul_left (mul_le_of_le_one_right'
    (prob_le_one : twoPointOff L β (A ∪ C) u v ≤ 1)) _

private theorem kernel_series (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (f : Mark) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) :
    markedContactKernel L β (fun _ E _ _ => f E) A C =
      ∑' E : Finset Site, ((kernelWeight L β A C E).toReal : ℂ) * f E := by
  let U := A ∪ C
  let s (E : Finset Site) : Set (Bond → Bool) := {ω | (E : Set Site) ∈ clustersOff U ω}
  let H (E : Set Site) : ℂ :=
    ((mergeRate L A E).toReal : ℂ) * ((mergeRate L C E).toReal : ℂ) * f E
  let T (E : Finset Site) := (s E).indicator (fun _ => H E)
  have hm (E : Finset Site) : MeasurableSet (s E) := Auxiliary45.measurableSet_mem_clustersOff U E
  have hfinite (D : Finset Site) (F : Set Site) : mergeRate L D F ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL D F)
  have hw (E : Finset Site) : (∫⁻ ω, ‖T E ω‖ₑ ∂percolationMeasure L β) =
      kernelWeight L β A C E * ‖f E‖ₑ := by
    rw [show (fun ω => ‖T E ω‖ₑ) = (s E).indicator (fun _ => ‖H E‖ₑ) by
      ext ω; by_cases h : ω ∈ s E <;> simp [T, h], lintegral_indicator_const (hm E)]
    simp only [H, eNorm_mul, Auxiliary93.enorm_real _ (hfinite _ _), kernelWeight, Auxiliary93.shapeProb, s, U]
    ac_rfl
  have hs : (∑' E, ∫⁻ ω, ‖T E ω‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    simp_rw [hw]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (kernel_finite hβ A C) (ENNReal.coe_ne_top (r := b))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun E => ?_
    obtain rfl | hE := E.eq_empty_or_nonempty
    · simp [kernelWeight, mergeRate]
    · apply mul_le_mul_right
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hf ⟨E, hE⟩)
  have hAttach (D : Finset Site) (E : Set Site) :
      (∑' x : E, ((attachWeight L D x : ℝ) : ℂ)) = ((mergeRate L D E).toReal : ℂ) := by
    rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ← Complex.ofReal_tsum]
    simp only [ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]
  have hp (E : Set Site) :
      (∑' x : E, ∑' y : E, ((attachWeight L A x : ℝ) : ℂ) *
        ((attachWeight L C y : ℝ) : ℂ) * f E) = H E := by
    simp only [tsum_mul_right, tsum_mul_left, hAttach, H]
  have hev : ∀ᵐ ω ∂percolationMeasure L β, ∀ E ∈ clustersOff U ω, (E : Set Site).Finite := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    rintro E ⟨x, _, rfl⟩
    exact (hω x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le U ω) hy)
  have hsum (ω : Bond → Bool) (hω : ∀ E ∈ clustersOff U ω, (E : Set Site).Finite) :
      (∑' E : clustersOff U ω, H E.1) = ∑' E, T E ω := by
    let H' (E : Set Site) := if E.Finite then H E else 0
    calc
      _ = ∑' E : clustersOff U ω, H' E.1 :=
        tsum_congr fun E => (ite_eq_left (hω E E.2)).symm
      _ = _ := by
        rw [tsum_subtype (clustersOff U ω) H']
        rw [← tsum_subtype_eq_of_support_subset (s := {E : Set Site | E.Finite})
          (f := (clustersOff U ω).indicator H') (by
            intro E hE
            by_contra h
            change ¬ E.Finite at h
            exact hE (by simp [H', h]))]
        refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun q => (clustersOff U ω).indicator H' q.1)).symm.trans ?_
        refine tsum_congr fun E => ?_
        change (clustersOff U ω).indicator H' (E : Set Site) = T E ω
        simp [H', T, s, Set.indicator_apply]
  unfold markedContactKernel
  simp_rw [hp]
  rw [integral_congr_ae (hev.mono hsum), integral_tsum
    (fun E => (measurable_const.indicator (hm E)).aestronglyMeasurable) hs]
  refine tsum_congr fun E => ?_
  rw [integral_indicator_const _ (hm E)]
  simp only [kernelWeight, Auxiliary93.shapeProb, H, s, U, measureReal_def, Complex.real_smul,
    ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc]

private theorem kernel_norm (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (f : Mark) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) :
    ‖markedContactKernel L β (fun _ E _ _ => f E) A C‖ₑ ≤ (b : ℝ≥0∞) * Auxiliary93.kernel L β A C := by
  rw [kernel_series hL hβ A C f b hf, Auxiliary93.kernel_expand hβ, ← ENNReal.tsum_mul_left]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun E => ?_)
  obtain rfl | hE := E.eq_empty_or_nonempty
  · simp [kernelWeight, mergeRate]
  · rw [eNorm_mul, Auxiliary93.enorm_real _ (ne_top_of_le_ne_top (kernel_finite hβ A C) (le_tsum _ E)),
      mul_comm (b : ℝ≥0∞)]
    apply mul_le_mul_right
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hf ⟨E, hE⟩)

private noncomputable def coef (L : ℕ) (β : ℝ≥0) (θ : Freq) (f : Mark) (A C : Shape) : ℂ :=
  (∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.1 (z +ᵥ C.1)) /
    ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)

private theorem coef_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (f : Mark) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (A C : Shape) :
    ‖coef L β θ f A C‖ₑ ≤ ENNReal.ofReal (b / flowG L β ^ 2) := by
  let D := chiReal L β * A.1.card * C.1.card
  let G := flowG L β ^ 2
  have hd : 0 < D := mul_pos (mul_pos (Auxiliary140.chi_pos hβ) (Nat.cast_pos.mpr A.2.card_pos))
    (Nat.cast_pos.mpr C.2.card_pos)
  have hG : 0 < G := sq_pos_of_pos (Auxiliary243.flowG_pos hL hβ)
  have hshift (z : Site) :
      ‖((Auxiliary93.kernel L β A.1 (C.1.image (· + z))).toReal : ℂ)‖ₑ =
        Auxiliary93.kernel L β A.1 (z +ᵥ C.1) := by
    rw [Auxiliary257.finset_vadd_eq_image, Auxiliary93.enorm_real _]
    rw [Auxiliary93.kernel_expand hβ]
    exact kernel_finite hβ _ _
  have hK := Auxiliary93.kernel_shift_majorant hL hβ A.1 C.1
  simp_rw [hshift] at hK
  rw [coef, show flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card = G * D by dsimp [G, D]; ring,
    Auxiliary140.enorm_div_real _ (mul_pos hG hd)]
  calc
    _ ≤ ((b : ℝ≥0∞) * ENNReal.ofReal D) / ENNReal.ofReal (G * D) := by
      apply ENNReal.div_le_div_right
      refine eNorm_tsum_le_tsum_eNorm.trans ?_
      refine le_trans (b := (b : ℝ≥0∞) * ∑' z : Site, Auxiliary93.kernel L β A.1 (z +ᵥ C.1))
        ?_ (mul_le_mul_right hK _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun z => ?_
      rw [eNorm_mul, ← ofReal_norm (mFourier z θ), Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one, one_mul]
      exact kernel_norm hL hβ _ _ f b hf
    _ = _ := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg,
        ← ENNReal.ofReal_div_of_pos (mul_pos hG hd)]
      congr 1
      change (b : ℝ) * D / (G * D) = b / G
      field_simp [hG.ne', hd.ne']

private theorem block_sum (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {f g : Mark} {b : ℝ≥0} (hf : ∀ E : Shape, ‖f E.1‖ ≤ b)
    (hc : IsCovariant θ g) (hg : sq L β g < ⊤) (A : Shape) :
    markedBlock L β (fun _ E _ _ => f E) g A.1 =
      ∑' C : Shape, ((prob L β C).toReal : ℂ) * coef L β θ f A C * g C.1 := by
  unfold markedBlock
  rw [finLift_coe]
  let F : Mark := finLift fun C : Finset Site =>
    (∑' z : Site, markedContactKernel L β (fun _ E _ _ => f E) A.1 (z +ᵥ C) *
        g ((z +ᵥ C : Finset Site) : Set Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.card : ℝ) : ℂ)
  change volumeBiasedComplex L β (fun _ C => F C) = _
  have he (C : Shape) : F C.1 = coef L β θ f A C * g C.1 := by
    simp only [F, finLift_coe, coef]
    rw [div_mul_eq_mul_div, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun z => ?_
    rw [Finset.coe_vadd_finset, hc C.1 C.1.finite_toSet z]
    ring
  rw [complex_sum hβ F]
  · exact tsum_congr fun C => by rw [he]; ring
  · simp_rw [he, eNorm_mul]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (b / flowG L β ^ 2) *
      ∑' C : Shape, prob L β C * ‖g C.1‖ₑ) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mass_l1 hβ hg))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    rw [mul_left_comm]
    exact mul_le_mul_left (coef_bound hL hβ θ f b hf A C) _

theorem block_clip_tendsto (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {f g : Mark} {b : ℝ≥0} (hf : ∀ E : Shape, ‖f E.1‖ ≤ b)
    (hc : IsCovariant θ g) (hg : sq L β g < ⊤) (A : Shape) :
    Tendsto (fun k => markedBlock L β (fun _ E _ _ => f E) (clip k g) A.1) atTop
      (𝓝 (markedBlock L β (fun _ E _ _ => f E) g A.1)) := by
  have hclip (k : ℕ) : sq L β (clip k g) < ⊤ := by
    refine lt_of_le_of_lt (Auxiliary265.volumeBiased_mono' fun E => ?_) hg
    apply pow_le_pow_left' _ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (clip_le k g E)
  have heq (k : ℕ) := block_sum hL hβ hf (clip_cov hc k) (hclip k) A
  simp_rw [heq, block_sum hL hβ hf hc hg A]
  let c := ENNReal.ofReal ((b : ℝ) / flowG L β ^ 2)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun C : Shape => (c * (prob L β C * ‖g C.1‖ₑ)).toReal) ?_ ?_ ?_
  · apply ENNReal.summable_toReal
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mass_l1 hβ hg).ne
  · exact fun C => tendsto_const_nhds.mul (clip_tendsto g C.1)
  · exact Eventually.of_forall fun k C => by
      rw [← toReal_eNorm, eNorm_mul, eNorm_mul, Auxiliary93.enorm_real _ (prob_ne_top hβ C)]
      apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (prob_ne_top hβ C) eNorm_ne_top))
      rw [mul_left_comm c, ← mul_assoc]
      gcongr
      · exact coef_bound hL hβ θ f b hf A C
      · rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (clip_le k g C.1)

/-- Schur's inequality with both endpoints restricted to the admissible shapes. -/
theorem boundary_sq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : ℝ≥0∞) (b : ℝ≥0)
    (r : Shape → Shape → ℂ) (k : Shape → Shape → ℝ) (v y : Mark)
    (hs : ∀ A C, k A C = k C A)
    (hr : ∀ A C, ‖r A C‖ ≤ (b : ℝ) * k A C)
    (hrow : ∀ A, 0 < prob L β A →
      (∑' C, prob L β C * ENNReal.ofReal (k A C)) = boundaryOverlapWeight L β A.1)
    (hy : ∀ A : Shape, y A.1 =
      if boundaryOverlapWeight L β A.1 ≤ a then
        -(∑' C : Shape, ((prob L β C).toReal : ℂ) * r A C *
          (if boundaryOverlapWeight L β C.1 ≤ a then v C.1 else 0))
      else 0) :
    sq L β y ≤ ((b : ℝ≥0∞) * a) ^ 2 * sq L β v := by
  let allowed (A : Shape) := 0 < prob L β A ∧ boundaryOverlapWeight L β A.1 ≤ a
  let J (A C : Shape) := if allowed A ∧ allowed C then ENNReal.ofReal (k A C) else 0
  rw [sq_sum hβ, sq_sum hβ]
  apply schur (prob L β) J (fun A => v A.1) (fun A => y A.1) a (b : ℝ≥0∞)
  · intro A C
    by_cases ha : allowed A <;> by_cases hc : allowed C <;> simp only [J, ha, hc, hs A C,
      and_true, and_false, ite_true, ite_false]
  · intro A
    by_cases ha : allowed A
    · refine (tsum_le_tsum (fun C => mul_le_mul_right ?_ (prob L β C))).trans
        ((hrow A ha.1).trans_le ha.2)
      by_cases hc : allowed C
      · exact (ite_eq_left (And.intro ha hc)).le
      · exact (ite_eq_right (fun h : allowed A ∧ allowed C => hc h.2)).trans_le bot_le
    · simp [J, ha]
  · intro A hp
    rw [hy]
    by_cases ha : boundaryOverlapWeight L β A.1 ≤ a
    · rw [ite_eq_left ha, eNorm_neg, ← ENNReal.tsum_mul_left]
      refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun C => ?_)
      rcases eq_or_ne (prob L β C) 0 with h0 | h0
      · simp [h0]
      by_cases hc : boundaryOverlapWeight L β C.1 ≤ a
      · rw [ite_eq_left hc, show J A C = ENNReal.ofReal (k A C) from
            ite_eq_left (show allowed A ∧ allowed C from ⟨⟨hp, ha⟩, ⟨pos_iff_ne_zero.mpr h0, hc⟩⟩), eNorm_mul, eNorm_mul, Auxiliary93.enorm_real _ (prob_ne_top hβ C)]
        have ht : ‖r A C‖ₑ ≤ (b : ℝ≥0∞) * ENNReal.ofReal (k A C) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (hr A C)
        calc
          _ ≤ prob L β C * ((b : ℝ≥0∞) * ENNReal.ofReal (k A C)) * ‖v C.1‖ₑ := by gcongr
          _ = _ := by ac_rfl
      · simp [hc]
    · simp [ha]

end Z6.Auxiliary1208

end
