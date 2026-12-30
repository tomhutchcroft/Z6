module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Domination of the mixed contact kernel -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

section
open Auxiliary77 (Site Shape shift)

private noncomputable def weightENN (L : ℕ) (A : Finset Site) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (attachWeight L A x)

private noncomputable def contactMass (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ≥0∞ :=
  ∑' u, ∑' v, weightENN L A.1 u * twoPointOff L β (A.1 ∪ C.1) u v * weightENN L C.1 v

private theorem weightENN_sum {L : ℕ} (hL : 1 ≤ L) (A : Shape) :
    ∑' x, weightENN L A.1 x = A.1.card := by
  change (∑' x, ENNReal.ofReal (attachWeight L A.1 x)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary257.attachWeight_nonneg L A.1)
    (Auxiliary257.summable_attachWeight L A.1)]
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A.1)
    (fun x hx => Auxiliary77.attachWeight_zero_of_notMem L A.1 x hx), Auxiliary77.attach_total hL]
  simp

private theorem contactMass_row_ne_top (L : ℕ) (β : ℝ≥0) (A C : Shape) (u : Site) :
    (∑' v, weightENN L A.1 u * twoPointOff L β (A.1 ∪ C.1) u v * weightENN L C.1 v) ≠ ⊤ := by
  have hC : (∑' v, weightENN L C.1 v) ≠ ⊤ :=
    Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L C.1) (Auxiliary257.summable_attachWeight L C.1)
  have hA : weightENN L A.1 u ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hC) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  exact mul_le_mul_left (mul_le_of_le_one_right' (show
    twoPointOff L β (A.1 ∪ C.1) u v ≤ 1 from prob_le_one)) _

private theorem contactMass_toReal (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (contactMass L β A C).toReal = Auxiliary77.contact L β A C := by
  rw [contactMass, Auxiliary77.contact, ENNReal.tsum_toReal_eq (contactMass_row_ne_top L β A C)]
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul, weightENN,
      ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg L _ _)]
  · intro v
    have h : twoPointOff L β (A.1 ∪ C.1) u v ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) ENNReal.ofReal_ne_top

private theorem marked_one_eq_contact (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    markedContactKernel L β (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L β A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one, ← contactMass_toReal]
  rfl

private theorem contactMass_le (L : ℕ) (β : ℝ≥0) (A C : Shape) (z : Site) :
    contactMass L β A (shift C z) ≤
      ∑' u : Site, ∑' v : Site,
        weightENN L A.1 u * twoPointOff L β A.1 u (v + z) * weightENN L C.1 v := by
  classical
  unfold contactMass
  refine tsum_le_tsum fun u => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  change (∑' v, weightENN L A.1 u * twoPointOff L β (A.1 ∪ (shift C z).1) u (v + z) *
    weightENN L (shift C z).1 (v + z)) ≤ _
  refine tsum_le_tsum fun v => ?_
  rw [show weightENN L (shift C z).1 (v + z) = weightENN L C.1 v from
    congrArg ENNReal.ofReal (Auxiliary77.attach_shift L C v z)]
  have hoff : twoPointOff L β (A.1 ∪ (shift C z).1) u (v + z) ≤
      twoPointOff L β A.1 u (v + z) :=
    measure_mono fun ω hω => Auxiliary227.clusterOff_mono Finset.subset_union_left ω u hω
  exact mul_le_mul_left (mul_le_mul_right hoff _) _

private theorem attachMoment_full_sum (L : ℕ) (β : ℝ≥0) (A : Shape) :
    (∑' u, weightENN L A.1 u * offMoment L β A.1 1 u) = attachMoment L β A.1 1 := by
  classical
  change _ = ∑' u : ↥((A.1 : Set Site)ᶜ), weightENN L A.1 u * offMoment L β A.1 1 u
  rw [tsum_subtype ((A.1 : Set Site)ᶜ) (fun u : Site => weightENN L A.1 u *
    offMoment L β A.1 1 u)]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ A.1
  · simp [hu, offMoment_of_mem L β hu one_ne_zero]
  · simp [hu]

private theorem contactMass_total_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Shape) :
    (∑' z, contactMass L β A (shift C z)) ≤ attachMoment L β A.1 1 * C.1.card := by
  refine (tsum_le_tsum (contactMass_le L β A C)).trans_eq ?_
  rw [tsum_comm]
  calc
    _ = ∑' u, ∑' v, (weightENN L A.1 u * offMoment L β A.1 1 u) * weightENN L C.1 v := by
      refine tsum_congr fun u => ?_
      rw [tsum_comm]
      refine tsum_congr fun v => ?_
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
      congr 2
      simpa only [Equiv.coe_addLeft, Function.comp_def] using
        (Equiv.addLeft v).tsum_eq (twoPointOff L β A.1 u)
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left, weightENN_sum hL C]
      rw [ENNReal.tsum_mul_right, attachMoment_full_sum]

private theorem contact_total_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    (∑' z, Auxiliary77.contact L β A (shift C z)) ≤ (attachMoment L β A.1 1).toReal * C.1.card := by
  have hA : attachMoment L β A.1 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A.1)
  have h := contactMass_total_le hL β A C
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.natCast_ne_top _)) h
  rw [ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hA (ENNReal.natCast_ne_top _)) ((le_tsum _ z).trans h)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hR
  simpa only [contactMass_toReal] using hR

private theorem contact_total_symm (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (∑' z, Auxiliary77.contact L β A (shift C z)) = ∑' z, Auxiliary77.contact L β C (shift A z) := by
  rw [← (Equiv.neg Site).tsum_eq (fun z => Auxiliary77.contact L β C (shift A z))]
  refine tsum_congr fun z => ?_
  change _ = Auxiliary77.contact L β C (shift A (-z))
  rw [← Auxiliary77.contact_translate L β C (shift A (-z)) z, Auxiliary77.shift_shift,
    neg_add_cancel, Auxiliary77.shift_zero, Auxiliary77.contact_symm]

private theorem fourier_at_zero (z : Site) : mFourier z 0 = 1 := by
  simp [mFourier]

private theorem mixed_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    let mixed (θ : UnitAddTorus (Fin 6)) :=
      (∑' z, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift C z).1) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let rate (B : Shape) := (attachMoment L β B.1 1).toReal / (chiReal L β * B.1.card)
    ‖mixed k‖ ≤ (mixed 0).re ∧ (mixed 0).re ≤ min (rate A) (rate C) := by
  dsimp only
  simp_rw [marked_one_eq_contact, fourier_at_zero, one_mul, ← Complex.ofReal_tsum,
    ← Complex.ofReal_div, Complex.ofReal_re]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hC : 0 < (C.1.card : ℝ) := Nat.cast_pos.mpr C.2.card_pos
  have hden := mul_pos (mul_pos hχ hA) hC
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le]
    apply div_le_div_of_nonneg_right _ hden.le
    have hnorm (z : Site) :
        ‖mFourier z k * (Auxiliary77.contact L β A (shift C z) : ℂ)‖ =
          Auxiliary77.contact L β A (shift C z) := by
      rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Auxiliary77.contact_nonneg ..)]
    have hs := (Auxiliary77.majorant_summable hβ A C).of_nonneg_of_le
      (fun z => Auxiliary77.contact_nonneg L β A (shift C z)) (Auxiliary77.contact_shift_le L β A C)
    exact (norm_tsum_le_tsum_norm (hs.congr fun z => (hnorm z).symm)).trans_eq (tsum_congr hnorm)
  · refine le_min ?_ ?_
    · apply (div_le_div_of_nonneg_right (contact_total_le hL hβ A C) hden.le).trans_eq
      field_simp
    · rw [contact_total_symm L β A C]
      apply (div_le_div_of_nonneg_right (contact_total_le hL hβ C A) hden.le).trans_eq
      field_simp

private theorem lintegral_rooted_fst {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞) :
    ∫⁻ q, F q.1 ∂rootedLaw L β = volumeBiased L β F := by
  rw [lintegral_rootedLaw, volumeBiased_eq_tsum hβ]
  simp only [ENNReal.tsum_set_const]

private theorem integrable_row {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Set Site → ℂ}
    (hf : volumeBiased L β (fun C => ‖f C‖ₑ ^ 2) < ⊤)
    (row : Finset Site → ℂ) (hrow : ∀ C : Finset Site, ‖row C‖ ≤ ‖f C‖) :
    Integrable (fun q => finLift row q.1) (rootedLaw L β) := by
  classical
  let := isProbabilityMeasure_rootedLaw hβ
  have hm : AEStronglyMeasurable (fun q => finLift row q.1) (rootedLaw L β) :=
    ((Auxiliary52.meas_finLift row).comp measurable_fst).aestronglyMeasurable
  have hLp : MemLp (fun q => finLift row q.1) 2 (rootedLaw L β) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp) hm).mpr
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine (lintegral_mono (g := fun q => ‖f q.1‖ₑ ^ 2) ?_).trans_lt ?_
    · intro q
      apply pow_le_pow_left'
      rw [← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      by_cases hq : q.1.Finite
      · simpa [finLift, hq, hq.coe_toFinset] using hrow hq.toFinset
      · simp [finLift, hq]
    · rwa [lintegral_rooted_fst hβ (fun C => ‖f C‖ₑ ^ 2)]
  exact hLp.integrable (by norm_num)

private theorem block_identity {L : ℕ} {β : ℝ≥0} {k : UnitAddTorus (Fin 6)}
    {f : Set Site → ℂ} (hf : IsCovariant k f) (hG : 0 < flowG L β) (A : Shape) :
    let row (C : Finset Site) :=
      if h : C.Nonempty then
        ((∑' z, mFourier z k * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift ⟨C, h⟩ z).1) /
          ((chiReal L β * A.1.card * C.card : ℝ) : ℂ)) * f C
      else 0
    volumeBiasedComplex L β (fun _ C => finLift row C) =
      (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1 := by
  classical
  intro row
  rw [markedBlock, finLift_coe]
  let b (C : Finset Site) :=
    (∑' z : Site, markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C) *
      f ((z +ᵥ C : Finset Site) : Set Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.card : ℝ) : ℂ)
  have hrow (C : Finset Site) : row C = (flowG L β ^ 2 : ℂ) * b C := by
    by_cases hC : C.Nonempty
    · have hshift (z : Site) : z +ᵥ C = (shift ⟨C, hC⟩ z).1 := by
        rw [Auxiliary257.finset_vadd_eq_image]
        simp [shift, Finset.map_eq_image]
      have hcov (z : Site) : f ((z +ᵥ C : Finset Site) : Set Site) = mFourier z k * f C := by
        rw [Auxiliary257.finset_vadd_eq_image, Finset.coe_image, ← show z +ᵥ (C : Set Site) =
          (· + z) '' (C : Set Site) from by
            ext x
            simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z]]
        exact hf (C : Set Site) C.finite_toSet z
      have hs : (∑' z : Site, markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C) *
          f ((z +ᵥ C : Finset Site) : Set Site)) =
          (∑' z : Site, mFourier z k *
            markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift ⟨C, hC⟩ z).1) * f C := by
        rw [← tsum_mul_right]
        refine tsum_congr fun z => ?_
        rw [hcov, hshift]
        ring
      simp only [row, dite_eq_left hC, b, hs]
      have hG' : (flowG L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
      rw [show ((flowG L β ^ 2 * chiReal L β * A.1.card * C.card : ℝ) : ℂ) =
        (flowG L β ^ 2 : ℂ) * ((chiReal L β * A.1.card * C.card : ℝ) : ℂ) from by
          push_cast
          ring,
        ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hG'), div_mul_eq_mul_div]
    · have hE : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [row, b, hE]
  change _ = _ * volumeBiasedComplex L β (fun _ C => finLift b C)
  have hLift (C : Set Site) : finLift row C = (flowG L β ^ 2 : ℂ) * finLift b C := by
    by_cases hC : C.Finite <;> simp [finLift, hC, hrow]
  simp only [volumeBiasedComplex, hLift, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

end

set_option linter.unusedVariables false in
theorem mixed_contact_translation_kernel_bound_of_inputs
    (h_alternating_cluster_kernel : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A))
    {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0}
    (hst : βs < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    let rate (b : ℝ≥0) (A : Shape) := (attachMoment L b A.1 1).toReal / (chiReal L b * A.1.card)
    ∀ k : UnitAddTorus (Fin 6), (∀ A C : Shape, Summable (term β k A C) ∧
      ‖mixed β k A C‖ ≤ (mixed β 0 A C).re ∧
      (mixed β 0 A C).re ≤ min (rate β A) (rate β C)) ∧
    ∀ f ∈ clusterHilbert L β k, ∀ A : Shape,
      let row (C : Finset Site) := if h : C.Nonempty then mixed β k A ⟨C,h⟩ * f C else 0
      Integrable (fun q => finLift row q.1) (rootedLaw L β) ∧
      volumeBiasedComplex L β (fun _ C => finLift row C) =
        (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f (A.1 : Set Site) := by
  classical
  dsimp only
  intro k
  have hsum := (h_alternating_cluster_kernel L hL β hβ k).1
  refine ⟨fun A C => ⟨?_, mixed_bounds hL hβ k A C⟩, ?_⟩
  · change Summable (fun z => mFourier z k *
      markedContactKernel L β (fun _ _ _ _ => 1) A.1 (Auxiliary77.shift C z).1)
    simp_rw [marked_one_eq_contact]
    exact (hsum A C).2.2
  · intro f hf A
    have hG := Auxiliary243.flowG_pos hL hβ
    refine ⟨integrable_row hβ hf.2 _ ?_, block_identity hf.1 hG A⟩
    intro C
    by_cases hC : C.Nonempty
    · simp only [dite_eq_left hC, norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      have hb := (mixed_bounds hL hβ k A ⟨C, hC⟩).1.trans
        ((mixed_bounds hL hβ k A ⟨C, hC⟩).2.trans (min_le_left ..))
      refine hb.trans ((div_le_one (mul_pos (chiReal_pos (by simpa using hβ))
        (Nat.cast_pos.mpr A.2.card_pos))).2 ?_)
      have ha := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (susceptibility_lt_top hβ).ne)
        (Auxiliary49.attachMoment_one_le hL β A.1)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← chiReal_coe, mul_comm] using ha
    · simp [hC]

end Z6
