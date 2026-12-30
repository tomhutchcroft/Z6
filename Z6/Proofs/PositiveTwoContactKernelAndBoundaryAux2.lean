module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.FourierMarkRefinedBoundaryForm

/-!
# The positive two-contact kernel and its common boundary
cyc:kernel-bound
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2975
namespace PositiveTwoContactKernelAndBoundary
open Auxiliary77 (Shape Site shift)

private noncomputable def pathWeight (L : ℕ) (β : ℝ≥0) (A E C : Finset Site) : ℝ≥0∞ :=
  (Auxiliary93.shapeProb L β A E * mergeRate L A E) * Auxiliary93.edge L β E C

private theorem path_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑' p : Finset Site × Finset Site, pathWeight L β A p.1 p.2) ≠ ⊤ := by
  rw [tsum_prod']
  simp only [pathWeight, ENNReal.tsum_mul_left]
  apply ne_of_lt
  calc
    _ ≤ ∑' E : Finset Site, Auxiliary93.edge L β A E * susceptibility L β := by
      refine tsum_le_tsum fun E => (mul_le_mul_right (Auxiliary93.edge_row_le hL β E) _).trans_eq ?_
      unfold Auxiliary93.edge
      ac_rfl
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top ((Auxiliary93.edge_row_le hL β A).trans_lt
        (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))) (susceptibility_lt_top hβ)

private theorem path_summable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (f g : Set Site → ℂ)
    (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) :
    Summable fun p : Finset Site × Finset Site =>
      ((pathWeight L β A p.1 p.2).toReal : ℂ) * (f p.1 * g p.2) := by
  apply Summable.of_eNorm
  have ht := path_finite hL hβ A
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ht (ENNReal.coe_ne_top (r := b*d))) ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun ⟨E,C⟩ => ?_
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [pathWeight]
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [pathWeight, Auxiliary93.edge]
  rw [eNorm_mul, Auxiliary93.enorm_real _ (ne_top_of_le_ne_top ht (le_tsum _ (E,C)))]
  exact mul_le_mul_right (test_atom_bound hf hg ⟨C,hC⟩ ⟨E,hE⟩) _

private theorem contact_row {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ) (d : ℝ≥0)
    (hf : ∀ E : Shape, ‖F E.1‖ ≤ d) (A : Finset Site) :
    contactOperator L β F A =
      (∑' E : Finset Site, ((Auxiliary93.edge L β A E).toReal : ℂ) * F E) /
      ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) := by
  have ht := (Auxiliary93.edge_row_le hL β A).trans_lt (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))
  have hb : (∑' E : Finset Site, Auxiliary93.edge L β A E * ‖F E‖ₑ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ht (ENNReal.coe_lt_top (r := d)))
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun E => ?_
    rcases E.eq_empty_or_nonempty with rfl | hE
    · simp [Auxiliary93.edge]
    · exact mul_le_mul_right ((ofReal_norm _).symm.le.trans
        (by simpa using ENNReal.ofReal_le_ofReal (hf ⟨E,hE⟩))) _
  rw [contactOperator, finLift_coe]
  change _ * (∫ ω, ∑' E : clustersOff A ω, Auxiliary93.contactIntegrand L A F E.1 ∂percolationMeasure L β) = _
  rw [(Auxiliary93.contact_integral hL β A F hb).2.2, div_eq_mul_inv, mul_comm]

private theorem contact_uniform {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ) (d : ℝ≥0)
    (hf : ∀ E : Shape, ‖F E.1‖ ≤ d) (A : Shape) :
    ‖contactOperator L β F A.1‖ ≤ d / flowG L β := by
  let F' (E : Set Site) := if E.Finite ∧ E.Nonempty then F E else 0
  have hF (E : Set Site) : ‖F' E‖ ≤ d := by
    dsimp only [F']
    split_ifs with h
    · simpa only [h.1.coe_toFinset] using hf ⟨h.1.toFinset, h.1.toFinset_nonempty.mpr h.2⟩
    · simp
  have he : contactOperator L β F A.1 = contactOperator L β F' A.1 := by
    rw [contact_row hL hβ F d hf, contact_row hL hβ F' d (fun E => hF E.1)]
    congr 1
    refine tsum_congr fun E => ?_
    rcases E.eq_empty_or_nonempty with rfl | hE
    · simp [Auxiliary93.edge]
    · simp [F', hE]
  rw [he, div_eq_mul_inv]
  exact Auxiliary417.contactOperator_bound' hL hβ F' hF A.1

private theorem product_actual {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape)
    (f g : Set Site → ℂ) (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) :
    contactOperator L β (fun E => f E * contactOperator L β g E) A.1 =
      (∑' C : Finset Site, ∑' E : Finset Site, ((pathWeight L β A.1 E C).toReal : ℂ) *
        (f E * g C)) / ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ) := by
  have hb (E : Shape) : ‖f E.1 * contactOperator L β g E.1‖ ≤ b * (d / flowG L β) := by
    rw [norm_mul]
    exact mul_le_mul (hf E) (contact_uniform hL hβ g d hg E) (norm_nonneg _) b.coe_nonneg
  rw [contact_row hL hβ _ ⟨_, mul_nonneg b.coe_nonneg (div_nonneg d.coe_nonneg hG.le)⟩ hb,
    (path_summable hL hβ A.1 f g b d hf hg).tsum_comm, ← tsum_div_const, ← tsum_div_const]
  refine tsum_congr fun E => ?_
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [Auxiliary93.edge, pathWeight]
  rw [contact_row hL hβ g d hg, ← tsum_div_const, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_div_const, ← tsum_div_const]
  refine tsum_congr fun C => ?_
  simp only [pathWeight, Auxiliary93.edge, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  have he : (E.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  field_simp

private theorem tilt_actual {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    ((Auxiliary93.shapeProb L β ∅ C * C.card).toReal : ℂ) * (wt L β A C E).toReal * (inc L β A C E : ℂ) =
      ((pathWeight L β A E C).toReal : ℂ) := by
  simp only [pathWeight, Auxiliary93.edge, wt, ENNReal.toReal_mul, Complex.ofReal_mul]
  have h := congrArg Complex.ofReal (tilt_product hL β A C E)
  simp only [Complex.ofReal_mul] at h
  linear_combination -((C.card : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A E).toReal : ℂ) *
    ((mergeRate L E C).toReal : ℂ) * h

private theorem summable_atom {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (F : Finset Site → ℂ) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hF : ∀ E : Shape, ‖F E.1‖ₑ ≤ k) :
    Summable fun E : Finset Site => ((wt L β A C E).toReal : ℂ) * F E := by
  apply Summable.of_eNorm
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (wt_sum_finite hβ A C) hk) ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum (atom_norm_bound hβ A C F hF)

private theorem marked_product {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) {θ : UnitAddTorus (Fin 6)}
    (f g : Set Site → ℂ) (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d)
    (hcov : IsCovariant θ g) (A : Shape) :
    let error := fun C : Shape => ((prob L β C.1).toReal : ℂ) *
      (∑' p, residual L β θ f A C p) * g C.1
    Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.1 =
      contactOperator L β (fun E => f E * contactOperator L β g E) A.1 - ∑' C, error C := by
  intro error
  let M := Real.exp ((β : ℝ) * A.1.card)
  let t (C E : Finset Site) : ℂ := f E * g C
  let u (C E : Finset Site) : ℂ := (extra L β A.1 C E : ℂ) * t C E
  let v (C E : Finset Site) : ℂ := (inc L β A.1 C E : ℂ) * t C E
  let a : ℝ≥0∞ := (b*d : ℝ≥0)
  let c := ENNReal.ofReal M * a
  let S (F : Finset Site → Finset Site → ℂ) := series L β A.1 F
  let N (F : Finset Site → Finset Site → ℂ) (C : Shape) := normalizedSum L β A C (S F)
  let p (C : Shape) : ℂ := (prob L β C.1).toReal
  have ht : ∀ C E : Shape, ‖t C.1 E.1‖ₑ ≤ a := test_atom_bound hf hg
  have hu (C : Finset Site) (E : Shape) (h : C.Nonempty) : ‖u C E.1‖ₑ ≤ c := by
    dsimp only [u, c]
    rw [eNorm_mul, ← ofReal_norm ((extra L β A.1 C E.1 : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (extra_bounds hL β _ _ _).1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (extra_bounds hL β _ _ _).2) (ht ⟨C,h⟩ E)
  have hv (C E : Finset Site) : v C E = t C E + u C E := by
    simp only [v, u, inc_split, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hsum (F : Finset Site → Finset Site → ℂ) (k : ℝ≥0∞) (hk : k ≠ ⊤)
      (hF : ∀ C E : Shape, ‖F C.1 E.1‖ₑ ≤ k) :
      Summable (fun C => p C * N F C) := summable_normalized hβ A hG _
        (ENNReal.mul_ne_top hk (attach_ne_top hL hβ A)) (fun C => series_shift_bound hL hβ A C F hF)
  have hNt := hsum t a ENNReal.coe_ne_top ht
  have hNu := hsum u c hc (fun C E => hu C.1 E C.2)
  have hErr (C : Shape) : error C = p C * N u C := by
    dsimp only [error, p, N, S, u, t]
    rw [mul_assoc, residual_series hL hβ f g b hf hcov]
  have hS (C : Shape) : S v C.1 = S t C.1 + S u C.1 := by
    unfold S series
    simp_rw [hv, mul_add]
    exact (summable_atom hβ A.1 C.1 _ (ENNReal.coe_ne_top (r := b*d)) (ht C)).tsum_add
      (summable_atom hβ A.1 C.1 _ hc (fun E => hu C.1 E C.2))
  have hsh (C : Shape) (F : Finset Site → Finset Site → ℂ) (k : ℝ≥0∞) (hk : k ≠ ⊤)
      (hF : ∀ C E : Shape, ‖F C.1 E.1‖ₑ ≤ k) : Summable fun z : Site => S F (z +ᵥ C.1) :=
    Summable.of_eNorm (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hk (attach_ne_top hL hβ A)) (ENNReal.natCast_ne_top _))
      (series_shift_bound hL hβ A C F hF))
  have hN (C : Shape) : N v C = N t C + N u C := by
    unfold N normalizedSum
    rw [← add_div, ← (hsh C t a ENNReal.coe_ne_top ht).tsum_add
      (hsh C u c hc (fun D E => hu D.1 E D.2))]
    congr 1
    exact tsum_congr fun z => shifted C z ▸ hS (shift C z)
  have hvb (C E : Shape) : ‖v C.1 E.1‖ₑ ≤ a + c := by
    rw [hv]
    exact (eNorm_add_le ..).trans (add_le_add (ht C E) (hu C.1 E C.2))
  have hproduct : (∑' C, p C * N v C) = contactOperator L β
      (fun E => f E * contactOperator L β g E) A.1 := by
    rw [product_actual hL hβ hG A f g b d hf hg]
    dsimp only [p, N, S]
    rw [normalize_root_sum hβ A _ ((a + c) * attachMoment L β A.1 1)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hc⟩) (attach_ne_top hL hβ A))
      (fun C => series_shift_bound hL hβ A C v hvb)]
    congr 1
    refine tsum_congr fun C => ?_
    rw [series, ← tsum_mul_left]
    exact tsum_congr fun E => by
      unfold v t
      rw [← tilt_actual hL β A.1 C E]
      ring
  refine ⟨hNu.congr (fun C => (hErr C).symm), eq_sub_iff_add_eq.mpr ?_⟩
  rw [markedBlock_row hL hβ hG A f g b d hf hg, markedAt_series hL hβ A.1 f g b hf,
    tsum_congr hErr, ← hproduct]
  change (∑' C, p C * N t C) + (∑' C, p C * N u C) = _
  rw [← hNt.tsum_add hNu]
  exact tsum_congr fun C => by rw [hN, mul_add]

private noncomputable def ov (L : ℕ) (β : ℝ≥0) (E A C : Finset Site) : ℝ≥0∞ :=
  overlapFactor L β (E, A, C)

private theorem ov_le (L : ℕ) (β : ℝ≥0) (E A C : Finset Site) : ov L β E A C ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le)

private theorem tilt_error {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    ((Auxiliary93.shapeProb L β ∅ C * C.card).toReal : ℂ) * (wt L β A C E).toReal * (extra L β A C E : ℂ) =
      (((pathWeight L β A E C * ov L β E A C).toReal : ℝ) : ℂ) := by
  rw [ENNReal.toReal_mul (a := pathWeight L β A E C), Complex.ofReal_mul, ← tilt_actual hL β A C E, mul_assoc
    (_ * _) (inc L β A C E : ℂ)]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  unfold ov overlapFactor inc extra
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg β.coe_nonneg ENNReal.toReal_nonneg)))), Real.exp_neg]
  field_simp

private noncomputable def actualRow (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  (∑' p : Finset Site × Finset Site, pathWeight L β A p.1 p.2 * ov L β p.1 A p.2) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 2 * A.card)

private theorem row_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape) :
    (∑' C : Shape, prob L β C.1 * ENNReal.ofReal (∑' p, residual L β 0 (fun _ => 1) A C p).re) =
      actualRow L β A.1 := by
  let r (C : Shape) := ∑' p, residualWeight L β A C p
  let w (p : Finset Site × Finset Site) := pathWeight L β A.1 p.1 p.2 * ov L β p.1 A.1 p.2
  let D := flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card
  let X := series L β A.1 fun C E => (extra L β A.1 C E : ℂ)
  let k := ENNReal.ofReal (Real.exp ((β : ℝ) * A.1.card)) * attachMoment L β A.1 1
  have hk : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (attach_ne_top hL hβ A)
  have hN (C : Shape) : (∑' z : Site, ‖X (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card := by
    apply series_shift_bound hL hβ
    intro C E
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (extra_bounds hL β _ _ _).1]
    exact ENNReal.ofReal_le_ofReal (extra_bounds hL β _ _ _).2
  have hcov : IsCovariant 0 (fun _ => (1 : ℂ)) := fun _ _ z => by simp [fourier_at_zero]
  have hRC (C : Shape) : normalizedSum L β A C X = (r C : ℂ) := by
    simpa only [residual_zero, mul_one, one_mul, X, r] using
      (residual_series hL hβ (fun _ => 1) (fun _ => 1) 1 (fun _ => by simp) hcov A C).symm
  have hs : Summable fun C : Shape => (prob L β C.1).toReal * r C := by
    apply Complex.summable_ofReal.mp
    exact (summable_normalized hβ A hG X hk hN).congr fun C => by rw [hRC, Complex.ofReal_mul]
  have hr (C : Shape) : 0 ≤ (prob L β C.1).toReal * r C :=
    mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg (residual_nonneg hL β _ _))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have ha : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : (∑' p, w p) ≠ ⊤ := ne_top_of_le_ne_top (path_finite hL hβ A.1)
    (tsum_le_tsum fun _ => mul_le_of_le_one_right' (ov_le ..))
  have hR : actualRow L β A.1 ≠ ⊤ := ENNReal.div_ne_top hw (ENNReal.ofReal_pos.mpr hD).ne'
  have he : (((∑' C : Shape, (prob L β C.1).toReal * r C : ℝ)) : ℂ) =
      ((actualRow L β A.1).toReal : ℂ) := by
    rw [Complex.ofReal_tsum, tsum_congr (g := fun C : Shape =>
      ((prob L β C.1).toReal : ℂ) * normalizedSum L β A C X) (fun C => by rw [hRC, Complex.ofReal_mul])]
    rw [normalize_root_sum hβ A X k hk hN, actualRow, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hD.le, Complex.ofReal_div]
    apply congrArg (fun n : ℂ => n / (D : ℂ))
    change _ = (((∑' p, w p).toReal : ℝ) : ℂ)
    have hswap : (∑' p, w p) = ∑' C : Finset Site, ∑' E : Finset Site, w (E,C) := by
      rw [tsum_prod (f := fun E C => w (E,C)), tsum_comm]
    have hw' := hswap ▸ hw
    have hC (C : Finset Site) : (∑' E : Finset Site, w (E,C)) ≠ ⊤ :=
      ne_top_of_le_ne_top hw' (le_tsum (fun C : Finset Site => ∑' E : Finset Site, w (E,C)) C)
    rw [hswap, ENNReal.tsum_toReal_eq hC, Complex.ofReal_tsum]
    refine tsum_congr fun C => ?_
    rw [ENNReal.tsum_toReal_eq (fun E => ne_top_of_le_ne_top (hC C) (le_tsum _ E)),
      Complex.ofReal_tsum]
    dsimp only [X, series]
    rw [← tsum_mul_left]
    exact tsum_congr fun E => (mul_assoc _ _ _).symm.trans (tilt_error hL β A.1 C E)
  simp_rw [residual_zero, Complex.ofReal_re]
  change (∑' C : Shape, prob L β C.1 * ENNReal.ofReal (r C)) = _
  simp_rw [show ∀ C : Shape, prob L β C.1 * ENNReal.ofReal (r C) =
    ENNReal.ofReal ((prob L β C.1).toReal * r C) from fun C => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (prob_finite hβ C)]]
  rw [← ENNReal.ofReal_tsum_of_nonneg hr hs, Complex.ofReal_inj.mp he, ENNReal.ofReal_toReal hR]

private theorem ov_shift (L : ℕ) (β : ℝ≥0) (E A C : Finset Site) (z : Site) :
    ov L β (E.image (· + z)) (A.image (· + z)) (C.image (· + z)) = ov L β E A C := by
  simp only [ov, overlapFactor, Finset.coe_image, ← Set.image_inter (add_left_injective z),
    Auxiliary45.mergeRate_shift]

private theorem actual_shift (L : ℕ) (β : ℝ≥0) (A : Finset Site) (z : Site) :
    actualRow L β (A.image (· + z)) = actualRow L β A := by
  simp only [actualRow, Finset.card_image_of_injective _ (add_left_injective z), tsum_prod']
  congr 1
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun C => ?_
  simp only [Auxiliary93.translate_apply, pathWeight, Auxiliary93.shapeProb_shift, Auxiliary93.edge_shift, ov_shift,
    Finset.coe_image, Auxiliary45.mergeRate_shift]

private noncomputable def lastRow (L : ℕ) (β : ℝ≥0) (E A : Finset Site) : ℝ≥0∞ :=
  ∑' C : Finset Site, Auxiliary93.edge L β E C * ov L β E A C

private theorem last_shift (L : ℕ) (β : ℝ≥0) (E A : Finset Site) (z : Site) :
    lastRow L β (E.image (· + z)) (A.image (· + z)) = lastRow L β E A := by
  unfold lastRow
  rw [← (Auxiliary93.translate z).tsum_eq]
  exact tsum_congr fun C => by rw [Auxiliary93.translate_apply, Auxiliary93.edge_shift, ov_shift]

private theorem source_sum (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    (∑' p : Finset Site × Finset Site, pathWeight L β A p.1 p.2 * ov L β p.1 A p.2) =
      ∑' E : Finset Site, (Auxiliary93.shapeProb L β A E * mergeRate L A E) * lastRow L β E A := by
  rw [tsum_prod']
  exact tsum_congr fun E => by simp only [pathWeight, lastRow, mul_assoc, ENNReal.tsum_mul_left]

private theorem test_mass {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (test : Set Site → ℝ≥0∞) (ht : ∀ (A : Finset Site) (z : Site), test (A.image (· + z)) = test A) :
    (∫⁻ q, test q.2.1 * overlapFactor L β q ∂boundaryMeasure L β) =
      ∑' A : Shape, prob L β A.1 * (test A.1 * actualRow L β A.1) := by
  let χ := susceptibility L β
  let d := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 2)
  let Z := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let F (E A : Finset Site) := (Auxiliary93.shapeProb L β ∅ E / E.card) *
    (Auxiliary93.shapeProb L β E A * mergeRate L E A) * lastRow L β E A * test A
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd : 0 < flowG L β ^ 2 * chiReal L β ^ 2 := by positivity
  have hZ : Z = d * χ := by
    rw [show χ = ENNReal.ofReal (chiReal L β) by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]]
    dsimp only [Z,d]
    rw [← ENNReal.ofReal_mul hd.le]
    congr 1
    ring
  have hF (E A : Finset Site) (z : Site) : F (E.image (· + z)) (A.image (· + z)) = F E A := by
    have hh := Auxiliary93.shapeProb_shift L β ∅ E z
    simp only [Finset.image_empty] at hh
    simp only [F, hh, Finset.card_image_of_injective _ (add_left_injective z),
      Auxiliary93.shapeProb_shift, last_shift, Finset.coe_image, Auxiliary45.mergeRate_shift]
    rw [← Finset.coe_image, ht]
  have hl (E A : Finset Site) :
      (Auxiliary93.rootProb L β E / E.card) * Auxiliary93.edge L β E A * lastRow L β E A * test A =
      if 0 ∈ E then (A.card : ℝ≥0∞) * F E A else 0 := by
    rw [Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
    by_cases he : 0 ∈ E <;> simp only [he, ite_true, ite_false, ENNReal.zero_div, zero_mul, F, Auxiliary93.edge]
    ac_rfl
  have hr (E A : Finset Site) :
      (if 0 ∈ A then (E.card : ℝ≥0∞) * F E A else 0) =
        Auxiliary93.rootProb L β A * ((Auxiliary93.shapeProb L β A E * mergeRate L A E) * lastRow L β E A) * test A := by
    rw [Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, zero_mul]
    obtain rfl | he := E.eq_empty_or_nonempty
    · simp [F]
    have hen : (E.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.card_pos.ne'
    dsimp only [F]
    calc
      _ = ((Auxiliary93.shapeProb L β ∅ E / E.card * E.card) * Auxiliary93.shapeProb L β E A) *
        mergeRate L E A * lastRow L β E A * test A := by ac_rfl
      _ = _ := by rw [ENNReal.div_mul_cancel hen (ENNReal.natCast_ne_top _), Auxiliary93.pair_prob_swap hL,
                         Auxiliary45.mergeRate_symm L (E : Set Site) A]; ac_rfl
  have re := Auxiliary93.reroot_pair_ennreal F hF
  simp_rw [← hl, hr] at re
  rw [Auxiliary93.boundary_atoms hβ, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Auxiliary93.asBoundary]
  change (∑' p : Auxiliary93.Triple, Auxiliary93.raw L β p / Z * (test p.2.1 * ov L β p.1 p.2.1 p.2.2)) = _
  calc
    _ = (∑' E : Finset Site, ∑' A : Finset Site, Auxiliary93.rootProb L β E / E.card *
        Auxiliary93.edge L β E A * lastRow L β E A * test A) / Z := by
      rw [tsum_prod']
      simp_rw [tsum_prod', div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun E => tsum_congr fun A => ?_
      simp only [Auxiliary93.raw, lastRow, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun C => by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by
      rw [re, ← sum_shape (fun A : Finset Site => ∑' E : Finset Site, Auxiliary93.rootProb L β A *
        ((Auxiliary93.shapeProb L β A E * mergeRate L A E) * lastRow L β E A) * test A) (by simp [Auxiliary93.rootProb, mergeRate])]
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun A => ?_
      have ha : (A.1.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, actualRow, source_sum]
      rw [show ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card) = d * A.1.card by
        rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_natCast]]
      simp only [prob, Auxiliary93.rootProb, div_eq_mul_inv, hZ, χ,
        ENNReal.mul_inv (a := d) (.inl (ENNReal.ofReal_pos.mpr hd).ne') (.inl ENNReal.ofReal_ne_top)]
      conv_lhs => rw [← mul_one (percolationMeasure L β _)]
      rw [← ENNReal.mul_inv_cancel ha (ENNReal.natCast_ne_top _)]
      ring

private theorem residual_row {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape)
    (hA : 0 < prob L β A.1) :
    (∑' C : Shape, prob L β C.1 * ENNReal.ofReal (∑' p, residual L β 0 (fun _ => 1) A C p).re) =
      boundaryOverlapWeight L β A.1 := by
  classical
  let t : Set Site → ℝ≥0∞ := (translationClass A.1).indicator 1
  have he (D : Finset Site) (z : Site) :
      (↑(D.image (· + z)) : Set Site) = z +ᵥ (D : Set Site) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm z]
  have ht (D : Finset Site) (z : Site) : t (D.image (· + z)) = t D := by
    rw [he]; exact indicator_translationClass_vadd _ _ _
  have hmass := test_mass hL hβ hG t ht
  have htest (D : Shape) : t D.1 * actualRow L β D.1 = t D.1 * actualRow L β A.1 := by
    by_cases h : (D.1 : Set Site) ∈ translationClass A.1
    · obtain ⟨z, hz⟩ := h
      have hD : D.1 = A.1.image (· + z) := Finset.coe_injective (hz.symm.trans (he A.1 z).symm)
      rw [hD, actual_shift]
    · simp [t, Set.indicator_of_notMem h]
  simp_rw [htest, ← mul_assoc, ENNReal.tsum_mul_right, ← prob_vb hβ t] at hmass
  have hmass0 : volumeBiased L β t ≠ 0 := by
    rw [prob_vb hβ]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (le_tsum (fun D : Shape => prob L β D.1 * t D.1) A)
    simpa [t, mem_translationClass_self] using hA
  rw [row_sum hL hβ hG, boundaryOverlapWeight_eq, hmass, mul_comm,
    ENNReal.mul_div_cancel_right hmass0 (volumeBiased_indicator_ne_top hβ A.1)]

/-- Uniform finite mass without the scalar small-tolerance estimate. -/
theorem boundary_mass_le_four {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) (hη : eta1 L β ≤ 1) :
    boundaryMass L β ≤ 4 := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hmeasure := boundary_apply_exterior_square hβ hG Set.univ (fun _ _ => True)
  simp only [Set.mem_univ, and_self, Set.ofPred_true, ite_true, exterior_univ_eq_attachRate hL hβ hG]
    at hmeasure
  calc
    boundaryMass L β ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂boundaryMeasure L β :=
      lintegral_mono fun _ => ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le)
    _ = _ := by simp only [lintegral_const, one_mul, hmeasure, prob_vb hβ, finLift_coe]
    _ ≤ 4 := rate_square hβ hm hη

/-- The kernel bounds, boundary row and marked product at a fixed subcritical intensity.
The second-moment assumptions are needed only for the two integrated bounds. -/
theorem fixed_time_kernel {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) (hη : eta1 L β ≤ 1)
    (hop : volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) (fun _ => 1) A‖ₑ ^ 2) ≤ 2)
    (hboundary : volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β) :
    let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
    let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
      percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
    let G := flowG L β
    let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
    let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
      mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
    let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
    let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
        (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
      let C' := p.1 +ᵥ C.val
      let E := p.2.val
      let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
      let wt := μ * mergeRate L A.val E * mergeRate L E C'
      let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
      mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
    let R := fun θ f A C => ∑' p, residualTerm θ f A C p
    let R₀ := R 0 (fun _ => 1)
    (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
        G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
    (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (6 / G) ∧
    (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
    (∀ A : Sh, 0 < prob A →
      (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
    volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
    boundaryMass L β ≤ 4 ∧
    ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
      (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
      IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
      (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
        ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
      ∀ A : Sh,
        let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
        Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
          contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C := by
  have hG := Auxiliary243.flowG_pos hL hβ
  intro Sh pr G normal term B₀ residualTerm R R₀
  have hB₀ (A C : Sh) : B₀ A C = bare L β A.1 C.1 := by
    simp only [B₀, term, G, normal, bare, fourier_at_zero, one_mul, tsum_div_const]
  refine ⟨fun A C => hB₀ A C ▸ bare_sharp hL hβ hG A C, ?_,
    fun A C => residual_properties hL β A C, fun A => residual_row hL hβ hG A,
    hboundary, boundary_mass_le_four hL hβ hmean hη, ?_⟩
  · simp_rw [hB₀]
    exact square_bound hL hβ hG hmean hη hop
  · intro θ₁ θ₂ f g b d hb _ hg
    constructor
    · intro A C
      exact ⟨summable_term hL hβ θ₂ f b (fun E => (hb E).1) A C,
        residual_test hL hβ θ₂ f b (fun E => (hb E).1) A C⟩
    · exact marked_product hL hβ hG f g b d (fun E => (hb E).1) (fun E => (hb E).2) hg

end PositiveTwoContactKernelAndBoundary
end Auxiliary2975
end Z6
end
