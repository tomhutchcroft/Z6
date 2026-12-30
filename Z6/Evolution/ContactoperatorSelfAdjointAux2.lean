module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import TauCeti.Analysis.Fourier.Monomial
public import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Mass transport for the contact pair -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary45

@[expose] noncomputable def pairKernelTerm (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ)) : ℂ :=
  open Classical in
  if A.Finite ∧ B.Finite then
    ((mergeRate L A B).toReal : ℂ) * (conj (f A) * g B)
  else 0
private theorem pairKernelTerm_zero_first (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ))
    (hA : ¬A.Finite) : pairKernelTerm L f g A B = 0 := by
  simp [pairKernelTerm, hA]
theorem pairKernelTerm_zero_second (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ))
    (hB : ¬B.Finite) : pairKernelTerm L f g A B = 0 := by
  simp [pairKernelTerm, hB]
private theorem pairKernelTerm_shift (L : ℕ) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (x : Fin 6 → ℤ) (A B : Set (Fin 6 → ℤ)) :
    pairKernelTerm L f g ((· + x) '' A) ((· + x) '' B) =
      pairKernelTerm L f g A B := by
  have hA := Set.finite_image_iff ((add_left_injective x).injOn (s := A))
  have hB := Set.finite_image_iff ((add_left_injective x).injOn (s := B))
  unfold pairKernelTerm
  by_cases h : A.Finite ∧ B.Finite
  · have h' : (((· + x) '' A).Finite ∧ ((· + x) '' B).Finite) :=
      ⟨hA.mpr h.1, hB.mpr h.2⟩
    rw [ite_eq_left h', ite_eq_left h, Auxiliary45.mergeRate_shift,
      Auxiliary45.pairMark_shift θ f g hf hg x A B]
  · have h' : ¬(((· + x) '' A).Finite ∧ ((· + x) '' B).Finite) :=
      fun hh => h ⟨hA.mp hh.1, hB.mp hh.2⟩
    rw [ite_eq_right h', ite_eq_right h]

private theorem pairKernelTerm_swap (L : ℕ) (f g : Set (Fin 6 → ℤ) → ℂ)
    (A B : Set (Fin 6 → ℤ)) :
    pairKernelTerm L f g A B = conj (pairKernelTerm L g f B A) := by
  by_cases hA : A.Finite
  · by_cases hB : B.Finite
    · have hab : A.Finite ∧ B.Finite := ⟨hA, hB⟩
      have hba : B.Finite ∧ A.Finite := ⟨hB, hA⟩
      unfold pairKernelTerm
      rw [ite_eq_left hab, ite_eq_left hba,
        Auxiliary45.mergeRate_symm L B A, map_mul, Complex.conj_ofReal]
      simp [mul_comm]
    · have hab : ¬(A.Finite ∧ B.Finite) := fun h => hB h.2
      have hba : ¬(B.Finite ∧ A.Finite) := fun h => hB h.1
      unfold pairKernelTerm
      rw [ite_eq_right hab, ite_eq_right hba, map_zero]
  · have hab : ¬(A.Finite ∧ B.Finite) := fun h => hA h.1
    have hba : ¬(B.Finite ∧ A.Finite) := fun h => hA h.2
    unfold pairKernelTerm
    rw [ite_eq_right hab, ite_eq_right hba, map_zero]

private theorem measurable_site_pairKernel_component (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (Φ : ℂ → ℝ≥0∞) (hΦ : Φ 0 = 0)
    (x y : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool =>
      if cluster ω x = cluster ω y then 0
      else Φ (pairKernelTerm L f g (cluster ω x) (cluster ω y)) := by
  have hpair : Measurable fun ω : Bond → Bool =>
      Φ (pairKernelTerm L f g (cluster ω x) (cluster ω y)) := by
    apply Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => Φ (pairKernelTerm L f g A B))
    · intro A B hA
      rw [pairKernelTerm_zero_first L f g A B hA, hΦ]
    · intro A B hB
      rw [pairKernelTerm_zero_second L f g A B hB, hΦ]
  have hevent : {ω : Bond → Bool | cluster ω x = cluster ω y} =
      {ω | y ∈ cluster ω x} := by
    ext ω
    constructor
    · intro h
      change cluster ω x = cluster ω y at h
      change y ∈ cluster ω x
      rw [h]
      exact mem_cluster_self ω y
    · intro h
      change y ∈ cluster ω x at h
      change cluster ω x = cluster ω y
      exact (cluster_eq_of_mem h).symm
  have hm : MeasurableSet {ω : Bond → Bool | cluster ω x = cluster ω y} := by
    rw [hevent]
    exact Bridge.measurable_cluster x (measurableSet_mem y)
  exact Measurable.ite hm measurable_const hpair

private theorem pairKernel_component_mass_transport (L : ℕ) (β : ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (Φ : ℂ → ℝ≥0∞) (hΦ : Φ 0 = 0) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * Φ (pairKernelTerm L f g (cluster ω 0) B.1)
          ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        (A.1.encard : ℝ≥0∞) * Φ (pairKernelTerm L f g A.1 (cluster ω 0))
          ∂percolationMeasure L β := by
  apply Auxiliary45.pair_mass_transport (fun A B => Φ (pairKernelTerm L f g A B))
  · intro z A B
    rw [pairKernelTerm_shift L θ f g hf hg]
  · exact measurable_site_pairKernel_component L f g Φ hΦ

private noncomputable def sitePairKernel (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) : ℂ :=
  open Classical in
  if cluster ω x = cluster ω y then 0
  else pairKernelTerm L f g (cluster ω x) (cluster ω y)

private theorem measurable_sitePairKernel (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (x y : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => sitePairKernel L f g ω x y := by
  have hpair : Measurable fun ω : Bond → Bool =>
      pairKernelTerm L f g (cluster ω x) (cluster ω y) := by
    apply Auxiliary45.measurable_pair_of_zero_infinite (pairKernelTerm L f g)
    · exact pairKernelTerm_zero_first L f g
    · exact pairKernelTerm_zero_second L f g
  have hevent : {ω : Bond → Bool | cluster ω x = cluster ω y} =
      {ω | y ∈ cluster ω x} := by
    ext ω
    constructor
    · intro h
      change cluster ω x = cluster ω y at h
      change y ∈ cluster ω x
      rw [h]
      exact mem_cluster_self ω y
    · intro h
      change y ∈ cluster ω x at h
      change cluster ω x = cluster ω y
      exact (cluster_eq_of_mem h).symm
  have hm : MeasurableSet {ω : Bond → Bool | cluster ω x = cluster ω y} := by
    rw [hevent]
    exact Bridge.measurable_cluster x (measurableSet_mem y)
  exact Measurable.ite hm measurable_const hpair

private theorem sitePairKernel_shift (L : ℕ) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (ω : Bond → Bool) (z x y : Fin 6 → ℤ) :
    sitePairKernel L f g (shiftConfig z ω) (x + z) (y + z) =
      sitePairKernel L f g ω x y := by
  have hi : Function.Injective (fun a : Fin 6 → ℤ => a + z) := fun _ _ h =>
    add_right_cancel h
  have heq : (cluster (shiftConfig z ω) (x + z) =
      cluster (shiftConfig z ω) (y + z)) ↔ cluster ω x = cluster ω y := by
    simp only [cluster_shiftConfig]
    exact hi.image_injective.eq_iff
  unfold sitePairKernel
  by_cases hxy : cluster ω x = cluster ω y
  · have hxy' := heq.mpr hxy
    rw [ite_eq_left hxy', ite_eq_left hxy]
  · have hxy' := fun h => hxy (heq.mp h)
    rw [ite_eq_right hxy', ite_eq_right hxy,
      cluster_shiftConfig, cluster_shiftConfig,
      pairKernelTerm_shift L θ f g hf hg z]

private theorem sitePairKernel_norm_out (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :
    (∑' y : Fin 6 → ℤ, ‖sitePairKernel L f g ω 0 y‖ₑ) =
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ := by
  calc
    (∑' y : Fin 6 → ℤ, ‖sitePairKernel L f g ω 0 y‖ₑ) =
      ∑' y, if cluster ω y = cluster ω 0 then 0
        else ‖pairKernelTerm L f g (cluster ω 0) (cluster ω y)‖ₑ := by
      refine tsum_congr fun y => ?_
      unfold sitePairKernel
      by_cases h : cluster ω 0 = cluster ω y
      · rw [ite_eq_left h, eNorm_zero, ite_eq_left h.symm]
      · have hs : cluster ω y ≠ cluster ω 0 := fun h' => h h'.symm
        rw [ite_eq_right h, ite_eq_right hs]
    _ = _ := Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
      (fun B => ‖pairKernelTerm L f g (cluster ω 0) B‖ₑ)

private theorem sitePairKernel_norm_in (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :
    (∑' x : Fin 6 → ℤ, ‖sitePairKernel L f g ω x 0‖ₑ) =
      ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        (A.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g A.1 (cluster ω 0)‖ₑ := by
  calc
    (∑' x : Fin 6 → ℤ, ‖sitePairKernel L f g ω x 0‖ₑ) =
      ∑' x, if cluster ω x = cluster ω 0 then 0
        else ‖pairKernelTerm L f g (cluster ω x) (cluster ω 0)‖ₑ := by
      refine tsum_congr fun x => ?_
      unfold sitePairKernel
      by_cases h : cluster ω x = cluster ω 0
      · rw [ite_eq_left h, eNorm_zero, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    _ = _ := Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
      (fun A => ‖pairKernelTerm L f g A (cluster ω 0)‖ₑ)

private theorem pairKernel_complex_mass_transport (L : ℕ) (β : ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤) :
    (∫ ω, ∑' y, sitePairKernel L f g ω 0 y ∂percolationMeasure L β) =
      ∫ ω, ∑' x, sitePairKernel L f g ω x 0 ∂percolationMeasure L β := by
  have hmeas (x y : Fin 6 → ℤ) := measurable_sitePairKernel L f g x y
  have houtpoint :
      (∫⁻ ω, ∑' y, ‖sitePairKernel L f g ω 0 y‖ₑ ∂percolationMeasure L β) =
      ∫⁻ ω,
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
          ∂percolationMeasure L β :=
    lintegral_congr fun ω => sitePairKernel_norm_out L f g ω
  have hinpoint :
      (∫⁻ ω, ∑' x, ‖sitePairKernel L f g ω x 0‖ₑ ∂percolationMeasure L β) =
      ∫⁻ ω,
        ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
          (A.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g A.1 (cluster ω 0)‖ₑ
          ∂percolationMeasure L β :=
    lintegral_congr fun ω => sitePairKernel_norm_in L f g ω
  have hmass := pairKernel_component_mass_transport L β θ f g hf hg
    (fun z => ‖z‖ₑ) (by simp)
  have hme_out (y : Fin 6 → ℤ) :
      AEMeasurable (fun ω : Bond → Bool => ‖sitePairKernel L f g ω 0 y‖ₑ)
        (percolationMeasure L β) :=
    (measurable_eNorm.comp (hmeas 0 y)).aemeasurable
  have hme_in (x : Fin 6 → ℤ) :
      AEMeasurable (fun ω : Bond → Bool => ‖sitePairKernel L f g ω x 0‖ₑ)
        (percolationMeasure L β) :=
    (measurable_eNorm.comp (hmeas x 0)).aemeasurable
  have hout' :
      (∑' y, ∫⁻ ω, ‖sitePairKernel L f g ω 0 y‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    rw [← lintegral_tsum hme_out, houtpoint]
    exact hnorm.ne
  have hin' :
      (∑' x, ∫⁻ ω, ‖sitePairKernel L f g ω x 0‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    rw [← lintegral_tsum hme_in, hinpoint, ← hmass]
    exact hnorm.ne
  exact Auxiliary45.complex_integral_mass_transport L β (sitePairKernel L f g) hmeas
    (sitePairKernel_shift L θ f g hf hg) hout' hin'

private theorem pairKernel_norm_le (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ)) :
    ‖pairKernelTerm L f g A B‖ₑ ≤
      mergeRate L A B * (‖f A‖₊ : ℝ≥0∞) * (‖g B‖₊ : ℝ≥0∞) := by
  by_cases h : A.Finite ∧ B.Finite
  · rw [pairKernelTerm, ite_eq_left h]
    simp only [eNorm_mul]
    have hreal : ‖((mergeRate L A B).toReal : ℂ)‖ₑ =
        ENNReal.ofReal (mergeRate L A B).toReal := by
      calc
        ‖((mergeRate L A B).toReal : ℂ)‖ₑ = ‖(mergeRate L A B).toReal‖ₑ := by
          simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
        _ = _ := Real.eNorm_of_nonneg ENNReal.toReal_nonneg
    calc
      _ = ENNReal.ofReal (mergeRate L A B).toReal *
          (‖f A‖₊ : ℝ≥0∞) * (‖g B‖₊ : ℝ≥0∞) := by
        rw [hreal]
        simp [eNorm_eq_nnNorm, mul_assoc]
      _ ≤ _ := by
        gcongr
        exact ENNReal.ofReal_toReal_le
  · rw [pairKernelTerm, ite_eq_right h, eNorm_zero]
    exact zero_le

private theorem ennreal_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc
      a * b ≤ b * b := by gcongr
      _ = b ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := le_add_left le_rfl
  · calc
      a * b ≤ a * a := by gcongr
      _ = a ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := le_add_right le_rfl

theorem pairKernel_norm_le_sq (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ)) :
    ‖pairKernelTerm L f g A B‖ₑ ≤ mergeRate L A B *
      ((‖f A‖₊ : ℝ≥0∞) ^ 2 + (‖g B‖₊ : ℝ≥0∞) ^ 2) := by
  calc
    _ ≤ mergeRate L A B * (‖f A‖₊ : ℝ≥0∞) * (‖g B‖₊ : ℝ≥0∞) :=
      pairKernel_norm_le L f g A B
    _ = mergeRate L A B * ((‖f A‖₊ : ℝ≥0∞) * (‖g B‖₊ : ℝ≥0∞)) := by
      ac_rfl
    _ ≤ _ := by gcongr; exact ennreal_mul_le_sq_add_sq _ _

private theorem pairTerm_div_root (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ))
    (hA : A.Finite) (hA0 : (A.encard : ℝ≥0∞) ≠ 0) :
    Auxiliary45.pairTerm L f g A B / (((A.encard : ℝ≥0∞).toReal : ℂ)) =
      (((B.encard : ℝ≥0∞).toReal : ℂ)) * pairKernelTerm L f g A B := by
  by_cases hB : B.Finite
  · have hAtop : (A.encard : ℝ≥0∞) ≠ ⊤ := by
      exact_mod_cast (Set.encard_ne_top_iff.mpr hA)
    have ha : (((A.encard : ℝ≥0∞).toReal : ℂ)) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_ne_zero.mpr ⟨hA0, hAtop⟩)
    rw [Auxiliary45.pairTerm_eq]
    unfold pairKernelTerm
    rw [ite_eq_left (show A.Finite ∧ B.Finite from ⟨hA, hB⟩)]
    field_simp
  · rw [Auxiliary45.pairTerm_eq_zero_of_infinite_second L f g A B hB,
      pairKernelTerm_zero_second L f g A B hB]
    simp

theorem rootBracketComplex_pairTerm_eq_row
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℂ) :
    rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        Auxiliary45.pairTerm L f g A B.1) =
      ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (((B.1.encard : ℝ≥0∞).toReal : ℂ)) *
          pairKernelTerm L f g (cluster ω 0) B.1
        ∂percolationMeasure L β := by
  unfold rootBracketComplex
  apply integral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
  have hf : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    exact hfin (by rw [htop]; rfl)
  have hzero : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  change (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    Auxiliary45.pairTerm L f g (cluster ω 0) B.1) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = _
  rw [← tsum_div_const]
  apply tsum_congr
  intro B
  exact pairTerm_div_root L f g (cluster ω 0) B.1 hf hzero

private theorem tsum_cluster_partition_except_complex (ω : Bond → Bool)
    (hfin : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite)
    (A : Set (Fin 6 → ℤ)) (H : Set (Fin 6 → ℤ) → ℂ)
    (hs : Summable fun y : Fin 6 → ℤ => if cluster ω y = A then 0 else H (cluster ω y)) :
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else H (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        ((C.1.encard : ℝ≥0∞).toReal : ℂ) * H C.1 := by
  classical
  let S : Set {C : Set (Fin 6 → ℤ) // C ∈ clusters ω} := {C | C.1 ≠ A}
  let F (y : Fin 6 → ℤ) : ℂ := if cluster ω y = A then 0 else H (cluster ω y)
  have hC (C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}) : C.1.Finite := by
    obtain ⟨x, hx⟩ := C.2
    rw [← hx]
    exact hfin x
  calc
    (∑' y : Fin 6 → ℤ, F y) =
        ∑' p : Σ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, C.1,
          F (clusterMemberEquiv ω p) := ((clusterMemberEquiv ω).tsum_eq F).symm
    _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, ∑' y : C.1, F y.1 := by
      have hσ := hs.comp_injective (clusterMemberEquiv ω).injective
      exact hσ.tsum_sigma' fun C => by
        let := (hC C).fintype
        exact Summable.of_finite
    _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        S.indicator (fun C => ((C.1.encard : ℝ≥0∞).toReal : ℂ) * H C.1) C := by
      refine tsum_congr fun C => ?_
      let := (hC C).fintype
      have heq (y : C.1) : cluster ω y.1 = C.1 := by
        obtain ⟨x, hx⟩ := C.2
        exact (cluster_eq_of_mem (hx.symm ▸ y.2)).trans hx
      simp only [F, heq]
      by_cases h : C.1 = A
      · simp [S, h]
      · rw [ite_eq_right h, Set.indicator_of_mem (show C ∈ S from h),
          ← Set.coe_fintypeCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Complex.ofReal_natCast]
    _ = ∑' C : S, ((C.1.1.encard : ℝ≥0∞).toReal : ℂ) * H C.1.1 :=
      (tsum_subtype S (fun C => ((C.1.encard : ℝ≥0∞).toReal : ℂ) * H C.1)).symm
    _ = _ := (neqClusterEquiv ω A).tsum_eq
      (fun C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} =>
        ((C.1.encard : ℝ≥0∞).toReal : ℂ) * H C.1)

private theorem integral_sitePairKernel_eq_row
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤) :
    (∫ ω, ∑' y, sitePairKernel L f g ω 0 y ∂percolationMeasure L β) =
      ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        ((B.1.encard : ℝ≥0∞).toReal : ℂ) * pairKernelTerm L f g (cluster ω 0) B.1
        ∂percolationMeasure L β := by
  have hmeas : Measurable fun ω =>
      ∑' y, ‖sitePairKernel L f g ω 0 y‖ₑ :=
    Measurable.tsum fun y => (measurable_sitePairKernel L f g 0 y).eNorm
  have hnorm' : (∫⁻ ω, ∑' y, ‖sitePairKernel L f g ω 0 y‖ₑ
      ∂percolationMeasure L β) < ⊤ := by
    rw [lintegral_congr (sitePairKernel_norm_out L f g)]
    exact hnorm
  apply integral_congr_ae
  filter_upwards [ae_all_clusters_finite hβ, ae_lt_top hmeas hnorm'.ne] with ω hfin habs
  have hsite (y : Fin 6 → ℤ) : sitePairKernel L f g ω 0 y =
      if cluster ω y = cluster ω 0 then 0 else
        pairKernelTerm L f g (cluster ω 0) (cluster ω y) := by
    simp only [sitePairKernel, eq_comm]
  simp_rw [hsite]
  apply tsum_cluster_partition_except_complex ω hfin
  simpa only [← hsite] using (Summable.of_eNorm habs.ne :
    Summable fun y => sitePairKernel L f g ω 0 y)

theorem pairKernel_norm_swap {L : ℕ} {β : ℝ≥0}
    (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤) :
    (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L g f (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤ := by
  rw [pairKernel_component_mass_transport L β θ f g hf hg (fun z => ‖z‖ₑ)
    (by simp)] at hnorm
  refine lt_of_eq_of_lt (lintegral_congr fun ω => tsum_congr fun B => ?_) hnorm
  rw [pairKernelTerm_swap L g f (cluster ω 0) B.1]
  simp

private theorem sitePairKernel_swap (L : ℕ) (f g : Set (Fin 6 → ℤ) → ℂ)
    (ω : Bond → Bool) (x y : Fin 6 → ℤ) :
    sitePairKernel L f g ω x y = conj (sitePairKernel L g f ω y x) := by
  by_cases h : cluster ω x = cluster ω y
  · simp [sitePairKernel, h]
  · have h' : cluster ω y ≠ cluster ω x := Ne.symm h
    simp only [sitePairKernel, ite_eq_right h, ite_eq_right h']
    exact pairKernelTerm_swap L f g _ _

theorem rootBracketComplex_pairTerm_hermitian
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤) :
    rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, pairTerm L f g A B.1) =
      conj (rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, pairTerm L g f A B.1)) := by
  have hnorm' := pairKernel_norm_swap θ f g hf hg hnorm
  rw [rootBracketComplex_pairTerm_eq_row hβ f g, rootBracketComplex_pairTerm_eq_row hβ g f,
    ← integral_sitePairKernel_eq_row hβ f g hnorm, ← integral_sitePairKernel_eq_row hβ g f hnorm',
    pairKernel_complex_mass_transport L β θ f g hf hg hnorm, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with ω
  change (∑' x, sitePairKernel L f g ω x 0) = star (∑' x, sitePairKernel L g f ω 0 x)
  rw [tsum_star]
  exact tsum_congr fun x => sitePairKernel_swap L f g ω x 0

end Z6.Auxiliary45

end
