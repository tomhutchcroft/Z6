module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
public import Z6.Proofs.AdmissibleKernelSchurBoundsAux
public import Z6.Proofs.MixedContactPathSeriesDominationAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.FourierVarianceThresholds
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Evolution.GeneratorAux
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.BoxTruncation
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import all Z6.Proofs.EarlierClusterContactExposureTail
import all Z6.Proofs.ProjectedAttachmentOperatorTransport
/-! # Dissipation of the backward additive mark -/
@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary831
open Classical
open Auxiliary77 (Site Shape shift weight rawWeight)
open Auxiliary150 (atom)
open Auxiliary120 (present coupling Sample)
noncomputable section
abbrev n (A : Shape) : ℝ≥0∞ := A.1.card
abbrev mass (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (A : Shape) := ENNReal.ofReal (weight L b a A * chiReal L b / (A.1.card : ℝ) ^ 2)
abbrev both (L : ℕ) (b : ℝ≥0) (A B : Shape) := percolationMeasure L b (atom ∅ A ∩ atom ∅ B)
abbrev rate (L : ℕ) (A B : Shape) := mergeRate L A.1 B.1
abbrev pair (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (A B : Shape) := if A = B then 0 else mass L b a A * rate L A B * both L b A B / percolationMeasure L b (atom ∅ A)
abbrev join (A B : Shape) : Shape := ⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩
variable {L : ℕ} {s b t : ℝ≥0} {a : Shape → Site}
theorem npos (A : Shape) : 1 ≤ n A := by exact_mod_cast A.2.card_pos
theorem nfin (A : Shape) : n A ≠ ⊤ := ENNReal.natCast_ne_top _
theorem nz (A : Shape) : n A ≠ 0 := (zero_lt_one.trans_le (npos A)).ne'
theorem mass_n (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (A : Shape) : mass L b a A * n A ^ 2 = rawWeight L b a A * susceptibility L b := by
  rw [mass, weight, chiReal_coe, ← ENNReal.toReal_mul, ← ENNReal.toReal_natCast, ← ENNReal.toReal_pow, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_lt_top (ENNReal.mul_ne_top (Auxiliary77.rawWeight_ne_top hb a A) (susceptibility_lt_top hb).ne)
      (pow_ne_zero _ (nz A))).ne]
  exact ENNReal.div_mul_cancel (pow_ne_zero _ (nz A)) (ENNReal.pow_ne_top (nfin A))
theorem pair_eq (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (A B : Shape) : pair L b a A B = mass L b a A * (rate L A B * Auxiliary93.shapeProb L b A.1 B.1) ∨ pair L b a A B = 0 := by
  by_cases h : Disjoint B.1 A.1
  · have hne : A ≠ B := by
      rintro rfl; obtain ⟨x,hx⟩ := A.2; exact Finset.disjoint_left.mp h hx hx
    have hh := Auxiliary150.joint_atom L b (A := A) (n := 0) (B := fun _ => B) (by simpa [Auxiliary150.pathUnion] using h)
    simp only [Auxiliary150.pathAtoms, iInter_const] at hh; rw [pair, ite_eq_right hne, both, hh]
    by_cases hp : percolationMeasure L b (atom ∅ A) = 0
    · right; simp [hp]
    left
    rw [← mul_assoc, mul_right_comm _ (percolationMeasure L b (atom ∅ A)), ENNReal.mul_div_cancel_right hp (measure_ne_top _ _), mul_assoc]
    rfl
  right
  rw [pair]; split_ifs with hne
  · rfl
  have hem : atom ∅ A ∩ atom ∅ B = ∅ := by
    apply eq_empty_of_forall_notMem; intro ω hω; obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp h
    exact hne (Auxiliary150.atom_same_of_common hω.1 hω.2 hy hx)
  simp [both, hem]
theorem sum_mass (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) : ∑' A, mass L b a A * n A ^ 2 = susceptibility L b := by
  simp_rw [mass_n hb]
  rw [ENNReal.tsum_mul_right, Auxiliary77.rawWeight_total hb, one_mul]
theorem sum_mass_cube (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) : ∑' A, mass L b a A * n A ^ 3 = volumeMoment L b 2 := by
  simp_rw [pow_succ (n _) 2, ← mul_assoc, mass_n hb, mul_right_comm _ (susceptibility L b)]
  rw [ENNReal.tsum_mul_right, Auxiliary77.rawWeight_test hb, volumeBiased, ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
      (susceptibility_lt_top hb).ne]
  apply lintegral_congr_ae; filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  have hf := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 hω)
  have hn : hf.toFinset.Nonempty := ⟨0, hf.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
  simp [finLift, hf, hn, n, Auxiliary77.rep, shift, pow_two, hf.encard_eq_coe_toFinset_card]
theorem pair_row (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (A : Shape) : ∑' B, pair L b a A B * n B ^ 2 ≤ mass L b a A * (n A * volumeMoment L b 2) := by
  refine le_trans ?_ (mul_le_mul_right (Auxiliary49.attachMoment_le hL b A.1 2) (mass L b a A))
  rw [← Auxiliary49.lintegral_pair_sum_off_eq_attachMoment]
  have he := Auxiliary153.shape_mass_integral hb A.1 (fun B => (B.encard : ℝ≥0∞) * mergeRate L A.1 B)
  simp only [← mul_assoc, ← pow_two, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at he
  rw [← he, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun B => ?_
  rcases pair_eq L b a A B with h|h
  · rw [h]; unfold n rate; exact le_of_eq (by simp only [pow_two]; ac_rfl)
  · rw [h, zero_mul]; exact zero_le
theorem pair_moment (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) : (∑' p : Shape × Shape, pair L b a p.1 p.2 * (n p.1 * n p.2) ^ 2) < ⊤ := by
  rw [tsum_prod (f := fun A B => pair L b a A B * (n A * n B) ^ 2)]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (volumeMoment_lt_top hb 2) (volumeMoment_lt_top hb 2))
  conv_rhs => lhs; rw [← sum_mass_cube hb a]
  rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun A => ?_
  simp_rw [mul_pow, mul_left_comm _ (n A ^ 2)]
  rw [ENNReal.tsum_mul_left, pow_succ (n A) 2]
  exact (mul_le_mul_right (pair_row hL hb a A) _).trans_eq (by ac_rfl)
abbrev gain (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (H : Shape → ℂ) (p : Shape × Shape) := (pair L b a p.1 p.2).toReal * (conj (H p.1) * H p.2).re
abbrev loss (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (H : Shape → ℂ) := ∑' p : Shape × Shape, pair L b a p.1 p.2 * ‖H (join p.1 p.2) - H p.1 - H p.2‖ₑ ^ 2
abbrev energy (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (H : Shape → ℂ) := ∑' A, mass L b a A * ‖H A‖ₑ ^ 2
theorem finite_terms (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) {H : Shape → ℂ} {C : ℝ≥0∞} (hc : C ≠ ⊤) (h : ∀ A, ‖H A‖ₑ ≤ n A * C) :
    Summable (gain L b a H) ∧ loss L b a H < ⊤ ∧ energy L b a H < ⊤ := by
  have hp := pair_moment hL hb a
  have big (A B : Shape) : n A ≤ n A * n B := le_mul_of_one_le_right' (npos B)
  have big' (A B : Shape) : n B ≤ n A * n B := le_mul_of_one_le_left' (npos A)
  refine ⟨Summable.of_eNorm ?_, ?_, ?_⟩
  · apply ne_top_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hp ((ENNReal.pow_ne_top hc (n := 2)).lt_top))
    rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun ⟨A,B⟩ => ?_
    rw [gain, eNorm_mul, ← ofReal_norm ((pair L b a A B).toReal), Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc, ← mul_pow]
    refine mul_le_mul ENNReal.ofReal_toReal_le ?_ zero_le zero_le
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans ?_
    rw [ofReal_norm, eNorm_mul, ← ofReal_norm (conj _), RCLike.norm_conj, ofReal_norm, pow_two]
    exact mul_le_mul ((h A).trans (mul_le_mul_left (big A B) _)) ((h B).trans (mul_le_mul_left (big' A B) _)) zero_le zero_le
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hp
      (ENNReal.pow_lt_top (n := 2) (show 4 * C < ⊤ from ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hc))))
    rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun ⟨A,B⟩ => ?_; rw [mul_assoc, ← mul_pow]
    have hu : n (join A B) ≤ n A + n B := by
      unfold n join; dsimp; exact_mod_cast Finset.card_union_le A.1 B.1
    apply mul_le_mul_right; apply pow_le_pow_left'
    refine (eNorm_sub_le ..).trans ((add_le_add ((eNorm_sub_le ..).trans (add_le_add (h _) (h _))) (h _)).trans ?_)
    rw [← add_mul, ← add_mul, ← mul_assoc]; apply mul_le_mul_left
    refine (add_le_add (add_le_add (hu.trans (add_le_add (big A B) (big' A B))) (big A B)) (big' A B)).trans_eq ?_
    ring
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (susceptibility_lt_top hb)
      ((ENNReal.pow_ne_top hc (n := 2)).lt_top))
    rw [← sum_mass hb a, ← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun A => ?_
    rw [mul_assoc, ← mul_pow]; exact mul_le_mul_right (pow_le_pow_left' (h A) _) _
abbrev occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
abbrev coeff (L : ℕ) (s b : ℝ≥0) (A D : Shape) := D.1.card / (A.1.card : ℝ) * ((coupling L s b) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
  ((percolationMeasure L b) {ω | occurs A ω}).toReal
abbrev back (L : ℕ) (s b : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff L s b A D : ℂ) * f D
abbrev lift (f : Shape → ℂ) := finLift fun A => if hA : A.Nonempty then f ⟨A,hA⟩ else 0
abbrev freq := UnitAddTorus (Fin 6)
abbrev mark (L : ℕ) (b : ℝ≥0) (k : freq) (p : Bool) (f : Shape → ℂ) (A : Shape) := (A.1.card : ℂ) * (lift f A.1 - (if p then markProjection L b k (lift f) A.1 else 0))
abbrev kernel (L : ℕ) (t : ℝ≥0) (k : freq) (R : Shape → Shape → ℝ) (A C : Shape) := (∑' z : Site, mFourier z k * (R A (shift C z) : ℂ)) / ((chiReal L t * A.1.card * C.1.card : ℝ) : ℂ)
abbrev plusR (L : ℕ) (s t : ℝ≥0) (D : Shape → ℝ) (q : ℝ) (P : Shape → Prop) (A C : Shape) := if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L t 1 C.1 ≤ 2 then
    ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (coupling L s t {p | Auxiliary153.good D q (A.1 ∪ C.1) P u v p}).toReal * attachWeight L C.1 v
  else 0
theorem rows (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (D : Shape → ℝ) (q : ℝ) (P : Shape → Prop) (a : Shape → Site) (k : freq)
    (v : Shape → ℂ) (hv : (∑' A, ENNReal.ofReal (weight L t a A) * ‖v A‖ₑ ^ 2) = 1) :
    let w := weight L t a
    let K := kernel L t k (plusR L s t D q P)
    (∀ A, Summable fun C => (w C : ℂ) * K A C * v C) ∧
    ∀ A, ‖Auxiliary77.operate w K v A‖ ≤ 1 := by
  intro w K; have hk : ∀ A C, ‖K A C‖ ≤ 1 := by
    refine Auxiliary120.restricted_kernel_bound hL ht k (plusR L s t D q P) ?_ ?_
    · intro A C
      unfold plusR; split
      · exact tsum_nonneg fun u => tsum_nonneg fun v => mul_nonneg
          (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
          (Auxiliary257.attachWeight_nonneg ..)
      · exact le_rfl
    · intro A C
      unfold plusR; split
      · refine Auxiliary120.restricted_contact_bound hst A C
          (fun u v => {p | Auxiliary153.good D q (A.1 ∪ C.1) P u v p}) ?_
        rintro u v p ⟨B,E,hu,hv,hB,_,_,hp⟩
        exact Auxiliary120.exterior_path _ p (Auxiliary153.live D q _ p.1) (fun _ h => h.1) hu hv hB hp
      exact Auxiliary77.contact_nonneg ..
  have hw : ∀ A, 0 ≤ w A := fun _ => ENNReal.toReal_nonneg
  have hw1 := Auxiliary77.weight_hasSum ht a
  obtain ⟨hs, he⟩ := Auxiliary120.weighted_square_eq hw (f := v) (hv ▸ ENNReal.one_ne_top)
  refine ⟨fun A => (Auxiliary77.row_abs hw hw1 hk hs A).of_norm, fun A => ?_⟩
  refine (Auxiliary77.output_bound hw hw1 hk hs A).trans ?_; rw [mul_one]
  have hh := Auxiliary77.mean_sq_le hw hw1 hs
  rw [hv] at he
  have hh' := hh.trans (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 1 by norm_num) |>.mp (by simpa only [ENNReal.ofReal_one] using he.le))
  nlinarith
theorem bounded_back {f : Shape → ℂ} (hf : ∀ A, ‖f A‖ ≤ 1) (hc : ∀ A, 0 < percolationMeasure L b {ω | occurs A ω} → Summable (coeff L s b A) ∧ (∑' D, coeff L s b A D) = 1 ∧
      (∀ D, 0 ≤ coeff L s b A D)) (A : Shape) : ‖back L s b f A‖ ≤ 1 := by
  by_cases hp : percolationMeasure L b {ω | occurs A ω} = 0
  · simp [back, coeff, hp]
  obtain ⟨hs,he,hn⟩ := hc A (pos_iff_ne_zero.mpr hp)
  have h (D : Shape) : ‖(coeff L s b A D : ℂ) * f D‖ ≤ coeff L s b A D := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn D)]
    exact mul_le_of_le_one_right (hn D) (hf D)
  have h' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  exact (norm_tsum_le_tsum_norm h').trans ((h'.tsum_le_tsum h hs).trans_eq he)
theorem bounded_mark (L : ℕ) (b : ℝ≥0) (k : freq) (p : Bool) {f : Shape → ℂ} (hf : ∀ A, ‖f A‖ ≤ 1) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A, ‖mark L b k p f A‖ₑ ≤ n A * C := by
  let r := clusterInner L b (normalizedMark L b k) (lift f) / (Real.sqrt (phi L b k) : ℂ)
  refine ⟨1 + ‖r‖ₑ, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, eNorm_ne_top⟩, fun A => ?_⟩
  rw [mark, eNorm_mul, ← ofReal_norm (A.1.card : ℂ), Complex.norm_natCast, ENNReal.ofReal_natCast]
  apply mul_le_mul_right; refine (eNorm_sub_le ..).trans (add_le_add ?_ ?_)
  · simpa [lift, finLift_coe, A.2] using (ENNReal.ofReal_le_ofReal (hf A))
  split
  · have he : markProjection L b k (lift f) A.1 = r * fourierMark k A.1 := by
      unfold markProjection r; rw [normalizedMark, mul_div_assoc', div_mul_eq_mul_div]
    rw [he, eNorm_mul]
    exact mul_le_of_le_one_right' (by simpa using ENNReal.ofReal_le_ofReal (Auxiliary265.norm_fourierMark_le k A.1))
  · simp
open PercLib.Probability.FiniteProfile (expectation force)
open Auxiliary150 (Config touching determined)
abbrev box (L : ℕ) (A : Shape) := (Auxiliary218.finite_bonds L A.1.finite_toSet).toFinset
abbrev extend (F : Finset Bond) (σ : F → Bool) (e : Bond) := if h : e ∈ F then σ ⟨e,h⟩ else false
abbrev spr (e : Bond) (q : Sample) : Sample := (q.1, Function.update q.2 e true)
theorem box_val (L : ℕ) (s b : ℝ≥0) (A : Shape) {U : Set Sample} (hm : MeasurableSet U) (hu : ∀ q r : Sample, q.1 = r.1 → (∀ e ∈ touching A.1, q.2 e = r.2 e) → (q ∈ U ↔ r ∈ U)) :
    let F := box L A
    ((percolationMeasure L s).prod (percolationMeasure L b)).real U = expectation (fun e : F => 1 - Real.exp (-(b : ℝ) * bondRate L e))
        (fun σ => (percolationMeasure L s).real {ω | (ω, extend F σ) ∈ U}) := by
  intro F; let g := fun σ : F → Bool => percolationMeasure L s {ω | (ω, extend F σ) ∈ U}
  have he : ∀ᵐ η ∂percolationMeasure L b, percolationMeasure L s ((fun ω => (ω,η)) ⁻¹' U) = g (F.restrict η) := by
    filter_upwards [ae_open_has_positive_rate L b] with η hη; congr 1; ext ω; refine hu _ _ rfl ?_
    rintro e ⟨x,hx,he⟩; by_cases hf : e ∈ F
    · simp [extend, hf, Finset.restrict]
    · exact (Bool.eq_false_of_not_eq_true fun h => hf
        ((Auxiliary218.finite_bonds L A.1.finite_toSet).mem_toFinset.mpr ⟨hη e h,x,he,hx⟩)).trans (by simp [extend,hf])
  let μ (e : Bond) := ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b e)
  have hmap : (percolationMeasure L b).map (fun ω => F.restrict ω) = Measure.infinitePi (fun e : F => μ e) :=
    PercLib.Probability.infinitePi_map_comp_injective μ Subtype.val_injective
  rw [measureReal_def, Measure.prod_apply_symm hm, lintegral_congr_ae he,
    ← lintegral_map (measurable_of_finite g) (show Measurable (fun ω : Config => F.restrict ω) by
      exact measurable_pi_iff.mpr fun e => measurable_pi_apply e.1), hmap, lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
  rw [ENNReal.toReal_mul, Measure.infinitePi_singleton, tprod_fintype, ENNReal.toReal_prod]; congr 1
  refine Finset.prod_congr rfl fun e _ => ?_; change (μ e).real {σ e} = _
  cases σ e <;> simp [μ, coe_percolationProfile]
theorem box_deriv (L : ℕ) (hs : s ≤ b) (A : Shape) {U : Set Sample} (hm : MeasurableSet U) (hu : ∀ q r : Sample, q.1 = r.1 → (∀ e ∈ touching A.1, q.2 e = r.2 e) → (q ∈ U ↔ r ∈ U)) :
    HasDerivWithinAt (fun x : ℝ => (coupling L s x.toNNReal).real U) (∑ e : box L A, bondRate L e *
        ((coupling L s b).real (spr e ⁻¹' U) - (coupling L s b).real U)) (Ici (s : ℝ)) b := by
  let F := box L A
  let g (σ : F → Bool) := (percolationMeasure L s).real {ω | (ω, extend F σ) ∈ U}
  have hd := (Auxiliary27.expectation_opening_deriv (fun e : F => bondRate L e) (b - (s : ℝ)) g).comp (b : ℝ) ((hasDerivAt_id' (b : ℝ)).sub_const (s : ℝ))
  rw [mul_one] at hd; have he (x : ℝ) (hx : (s : ℝ) ≤ x) : (coupling L s x.toNNReal).real U =
      expectation (fun e : F => 1 - Real.exp (-(x - s) * bondRate L e)) g := by
    rw [coupling, box_val L s _ A hm hu, NNReal.coe_sub (by simpa using Real.toNNReal_le_toNNReal hx), Real.coe_toNNReal _ (s.coe_nonneg.trans hx)]
  refine (hd.hasDerivWithinAt.congr (fun x hx => he x hx) (he _ hs)).congr_deriv ?_
  have hf (e : F) : (coupling L s b).real (spr e ⁻¹' U) = expectation (fun e : F => 1 - Real.exp (-(b - (s : ℝ)) * bondRate L e))
        (fun σ => g (force e true σ)) := by
    have hy := hm.preimage (show Measurable (spr e) by unfold spr; fun_prop)
    rw [coupling, box_val L s _ A hy (fun p q hp hq => hu _ _ hp fun i hi => by
      by_cases h : i = e.val <;> simp [h, hq i hi]), NNReal.coe_sub hs]
    have hforce (σ : F → Bool) : Function.update (extend F σ) e.val true = extend F (force e true σ) := by
      ext i; by_cases h : i = e.val
      · subst i; simp [extend, e.2, force]
      by_cases hi : i ∈ F
      · have hn : (⟨i,hi⟩ : F) ≠ e := fun p => h (congrArg Subtype.val p)
        simp [extend, force, hi, h, hn]
      simp [extend, hi, h]
    apply congrArg (expectation _); funext σ; simp only [spr, Set.mem_preimage, g]
    exact congrArg (fun η => (percolationMeasure L s).real {ω | (ω,η) ∈ U}) (hforce σ)
  have hb := he b hs
  rw [Real.toNNReal_coe] at hb
  simp only [hf, hb, expectation, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  exact Finset.sum_comm
open Auxiliary150 (contact atom_measurable atom_determined)
abbrev event (A D : Shape) : Set Sample := {q | present q ∈ atom ∅ A ∧ q.1 ∈ atom ∅ D ∧ D.1 ⊆ A.1}
abbrev J (L : ℕ) (s b : ℝ≥0) (A D : Shape) := (coupling L s b).real (event A D)
abbrev step (e : Bond) (D : Shape) (p : Shape × Shape) : Set Sample := {q | q ∈ event p.1 D ∧ present q ∈ atom ∅ p.2 ∧ Disjoint p.1.1 p.2.1 ∧ e ∈ contact p.1.1 p.2.1}
theorem event_meas (A D : Shape) : MeasurableSet (event A D) := ((atom_measurable _ A).preimage Auxiliary120.measurable_present).inter
    (((atom_measurable _ D).preimage measurable_fst).inter (MeasurableSet.const _))
theorem step_meas (e : Bond) (D : Shape) (p : Shape × Shape) : MeasurableSet (step e D p) := (event_meas _ _).inter (((atom_measurable _ _).preimage Auxiliary120.measurable_present).inter
    (MeasurableSet.const _))
theorem event_det (A D : Shape) (q r : Sample) (h : ∀ i ∈ touching A.1, q.1 i = r.1 i ∧ q.2 i = r.2 i) : q ∈ event A D ↔ r ∈ event A D := by
  by_cases hd : D.1 ⊆ A.1
  · exact and_congr (atom_determined ∅ A _ _ fun i hi =>
      congrArg₂ or (h i hi.1).1 (h i hi.1).2) (and_congr (atom_determined ∅ D _ _ fun i hi => (h i (Auxiliary150.touch_mono hd hi.1)).1) Iff.rfl)
  · simp [event, hd]
theorem event_ext (hs : s ≤ b) (L : ℕ) (A B D : Shape) (hd : Disjoint A.1 B.1) : coupling L s b (event A D ∩ present ⁻¹' atom ∅ B) =
      coupling L s b (event A D) * Auxiliary93.shapeProb L b A.1 B.1 := by
  have hh : event A D ∩ present ⁻¹' atom ∅ B = event A D ∩ present ⁻¹' atom A.1 B := by
    ext p; refine and_congr_right fun hp => ?_
    have hx := (Auxiliary150.atom_delete (A := A) (U := ∅) (V := B.1) (by simpa using hd) (Finset.disjoint_empty_right _) (ω := present p)).mp hp.1
    have hy := Auxiliary150.atom_delete (A := B) (U := ∅) (V := A.1) (by simpa using hd.symm) (Finset.disjoint_empty_right _) (ω := present p)
    simpa only [Set.mem_preimage, Finset.empty_union, Auxiliary150.contactEvent_comm B.1 A.1, and_iff_left hx.2] using hy
  have he : Auxiliary93.shapeProb L b A.1 B.1 = coupling L s b (present ⁻¹' atom A.1 B) := by
    change percolationMeasure L b (atom A.1 B) = _
    rw [← Auxiliary120.map_present L hs, Measure.map_apply Auxiliary120.measurable_present (atom_measurable _ _)]
  rw [hh, he]
  simp only [show coupling L s b = Auxiliary150.law L s b from rfl, Auxiliary150.sample_apply, Set.preimage_inter]
  let S := Sum.elim id id ⁻¹' touching A.1
  refine Auxiliary150.bernoulli_inter _ (disjoint_compl_right (a := S)) (Auxiliary150.splitSample.measurable (event_meas _ _))
    (Auxiliary150.splitSample.measurable ((atom_measurable _ _).preimage Auxiliary120.measurable_present)) ?_ ?_
  · intro f g h
    exact event_det _ _ _ _ fun i hi => ⟨h (.inl i) hi, h (.inr i) hi⟩
  · intro f g h
    exact atom_determined _ _ _ _ fun i hi => congrArg₂ or (h (.inl i) hi.2) (h (.inr i) hi.2)
theorem root_event {D : Shape} {x : Site} (hx : x ∈ D.1) {p : Sample} {A : Shape} : p ∈ event A D ↔ p.1 ∈ atom ∅ D ∧ cluster (present p) x = (A.1 : Set Site) := by
  have ho (C : Shape) (ω : Config) (hc : x ∈ C.1) : ω ∈ atom ∅ C ↔ cluster ω x = (C.1 : Set Site) := by
    rw [Auxiliary150.atom_empty_iff]
    exact ⟨fun ⟨y,_,h⟩ => (cluster_eq_of_mem (show x ∈ cluster ω y from h.symm ▸ Finset.mem_coe.mpr hc)).trans h, fun h => ⟨x,hc,h⟩⟩
  constructor
  · rintro ⟨hA,hD,h⟩; exact ⟨hD,(ho _ _ (h hx)).mp hA⟩
  rintro ⟨hd,h⟩; have hm := cluster_mono (show p.1 ≤ present p from fun i =>
    Bool.le_iff_imp.mpr fun hi => by simp [present,hi]) x
  rw [h, (ho _ _ hx).mp hd] at hm; exact ⟨(ho _ _ (hm hx)).mpr h,hd,hm⟩
theorem spr_present (e : Bond) (p : Sample) : present (spr e p) = Function.update (present p) e true := by
  funext i; by_cases h : i = e <;> simp [present,h]
theorem step_val {e : Bond} {D : Shape} {p : Shape × Shape} {q : Sample} {x : Site} (hx : x ∈ D.1) (h : q ∈ step e D p) : cluster (present q) x = (p.1.1 : Set Site) ∧
    cluster (present (spr e q)) x = ((join p.1 p.2).1 : Set Site) := by
  obtain ⟨he,hB,_,u,hu,v,hv,hn,hu',hv'⟩ := h; have ha := ((root_event hx).mp he).2
  obtain ⟨y,_,hy⟩ := Auxiliary150.atom_empty_iff.mp hB; refine ⟨ha, ?_⟩
  rw [spr_present, Auxiliary631.cluster_update_true_merge ((Sym2.mem_and_mem_iff hn).mp ⟨hu',hv'⟩)
    (show u ∈ cluster (present q) x by rwa [ha]) (show v ∈ cluster (present q) y by rwa [hy]),
    ha,hy, join,Finset.coe_union]
theorem step_unique (e : Bond) (D : Shape) (q : Sample) {p r : Shape × Shape} (hp : q ∈ step e D p) (hr : q ∈ step e D r) : p = r := by
  obtain ⟨x,hx⟩ := D.2; obtain ⟨h₁,h₂⟩ := step_val hx hp; obtain ⟨h₃,h₄⟩ := step_val hx hr
  have he := Finset.coe_injective (h₁.symm.trans h₃)
  have hu : p.1.1 ∪ p.2.1 = r.1.1 ∪ r.2.1 := Finset.coe_injective (h₂.symm.trans h₄)
  refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
  have aux (A B : Finset Site) (h : Disjoint A B) : (A ∪ B) \ A = B := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun hi => hi.1.resolve_left hi.2, fun hi => ⟨Or.inr hi, fun h' => Finset.disjoint_left.mp h h' hi⟩⟩
  rw [← aux _ _ hp.2.2.1,hu,he,aux _ _ hr.2.2.1]
theorem step_exists (e : Bond) (D : Shape) (q : Sample) (hf : ∀ x, (cluster (present q) x).Finite) {x : Site} (hx : x ∈ D.1) (hd : q.1 ∈ atom ∅ D)
    (hne : cluster (present (spr e q)) x ≠ cluster (present q) x) :
    ∃ p, q ∈ step e D p := by
  rw [spr_present] at hne
  have hc := mt (fun h => Set.Subset.antisymm (Auxiliary631.cluster_update_true_subset (e := e)
      (x := x) (ω := present q) h) (cluster_mono (Auxiliary631.le_update_true _ _) _)) hne
  push Not at hc
  obtain ⟨⟨v,hv,hvx⟩,u,hu,hux⟩ := hc
  let C (z : Site) : Shape := ⟨(hf z).toFinset, z, (hf z).mem_toFinset.mpr (mem_cluster_self _ _)⟩
  have hm (z y : Site) : y ∈ (C z).1 ↔ y ∈ cluster (present q) z := (hf z).mem_toFinset
  have hdis : Disjoint (C x).1 (C v).1 := by
    refine Finset.disjoint_left.mpr fun y hy hy' => hvx ?_
    rw [← cluster_eq_of_mem ((hm _ _).mp hy), cluster_eq_of_mem ((hm _ _).mp hy')]
    exact mem_cluster_self _ _
  exact ⟨(C x,C v), (root_event hx).mpr ⟨hd,(hf _).coe_toFinset.symm⟩,
    Auxiliary150.atom_empty_iff.mpr ⟨v,(hm _ _).mpr (mem_cluster_self _ _),(hf _).coe_toFinset.symm⟩, hdis,
    u,(hm _ _).mpr hux,v,(hm _ _).mpr (mem_cluster_self _ _),fun h => hvx (h ▸ hux),hu,hv⟩
abbrev dst (p : Shape × Shape) := join p.1 p.2
theorem step_sum (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A D : Shape) (e : Bond) : let μ := coupling L s b
    HasSum (fun p => ((if dst p = A then 1 else 0 : ℝ) - (if p.1 = A then 1 else 0)) *
        μ.real (step e D p)) (μ.real (spr e ⁻¹' event A D) - μ.real (event A D)) := by
  intro μ; let E := event A D; let F := spr e ⁻¹' E; have hm : MeasurableSet E := event_meas A D
  have hn : MeasurableSet F := hm.preimage (show Measurable (spr e) by unfold spr; fun_prop)
  have he (q : Sample) (h : q ∈ E \ F ∨ q ∈ F \ E) (hf : ∀ x, (cluster (present q) x).Finite) : ∃ p, q ∈ step e D p := by
    obtain ⟨x,hx⟩ := D.2; simp only [E,F,Set.mem_sdiff,Set.mem_preimage,root_event hx] at h
    exact step_exists _ _ _ hf hx (h.elim (fun h => h.1.1) (fun h => h.1.1))
      fun he => by rw [he] at h; exact h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
  have hv (p : Shape × Shape) (q : Sample) (h : q ∈ step e D p) : (q ∈ F \ E ↔ dst p = A) ∧ (q ∈ E \ F ↔ p.1 = A) := by
    obtain ⟨x,hx⟩ := D.2; have hh : dst p ≠ p.1 := by
      intro h'; obtain ⟨y,hy⟩ := p.2.2; exact Finset.disjoint_left.mp h.2.2.1
        (show y ∈ p.1.1 from (congrArg Subtype.val h') ▸ Finset.mem_union_right p.1.1 hy) hy
    have ho : q ∈ E ↔ p.1 = A := by
      rw [show E = event A D from rfl, root_event hx, (step_val hx h).1, and_iff_right h.1.2.1, Finset.coe_inj, Subtype.val_inj]
    have hu : q ∈ F ↔ dst p = A := by
      rw [show F = spr e ⁻¹' event A D from rfl, Set.mem_preimage, root_event hx, (step_val hx h).2,
        and_iff_right (show (spr e q).1 ∈ atom ∅ D from h.1.2.1), Finset.coe_inj, Subtype.val_inj]
    rw [Set.mem_sdiff, Set.mem_sdiff, ho, hu]; grind
  have hf : ∀ᵐ q ∂μ, ∀ x, (cluster (present q) x).Finite := by
    have h := Auxiliary45.ae_all_clusters_finite hb
    rw [← Auxiliary120.map_present L hs] at h; exact ae_of_ae_map Auxiliary120.measurable_present.aemeasurable h
  have aux (S : Set Sample) (P : Shape × Shape → Prop) (hS : ∀ q, q ∈ S → q ∈ E \ F ∨ q ∈ F \ E) (hP : ∀ p q, q ∈ step e D p → (q ∈ S ↔ P p)) :
      HasSum (fun p => (if P p then 1 else 0 : ℝ) * μ.real (step e D p)) (μ.real S) := by
    let T (p : Shape × Shape) := if P p then step e D p else ∅
    have ht : μ S = ∑' p, μ (T p) := by
      rw [← measure_iUnion]
      · apply measure_congr
        filter_upwards [hf] with q hq; simp only [Set.mem_iUnion, T, Set.mem_ite_empty_right]
        exact ⟨fun h => (he q (hS q h) hq).imp fun p hp => ⟨(hP p q hp).mp h,hp⟩, fun ⟨p,h,hp⟩ => (hP p q hp).mpr h⟩
      · intro p r h
        refine Set.disjoint_left.mpr fun q hq hr => h (step_unique e D q ?_ ?_)
        · exact (Set.mem_ite_empty_right .. |>.mp hq).2
        · exact (Set.mem_ite_empty_right .. |>.mp hr).2
      · intro p; unfold T; split <;> [exact step_meas ..; exact MeasurableSet.empty]
    rw [measureReal_def,ht, ENNReal.tsum_toReal_eq (fun p => measure_ne_top _ _)]
    exact (ENNReal.summable_toReal (ht ▸ measure_ne_top μ S : (∑' p, μ (T p)) ≠ ⊤)).hasSum.congr_fun
      (fun p => by by_cases h : P p <;> simp [T,h,measureReal_def])
  have h := (aux (F \ E) (fun p => dst p = A) (fun _ => Or.inr) (fun p q h => (hv p q h).1)).sub
    (aux (E \ F) (fun p => p.1 = A) (fun _ => Or.inl) (fun p q h => (hv p q h).2))
  rw [measureReal_sdiff' hm,measureReal_sdiff' hn,Set.union_comm E F,sub_sub_sub_cancel_left] at h
  apply h.congr_fun; intro p; split_ifs <;> ring
theorem rate_box (L : ℕ) (A X Y : Shape) (hs : X.1 ⊆ A.1) (hd : Disjoint X.1 Y.1) : (∑ e : box L A, if e.val ∈ contact X.1 Y.1 then bondRate L e else 0) = (rate L X Y).toReal := by
  have hd' : Disjoint (Y.1 : Set Site) X.1 := by simpa using hd.symm
  let f := Auxiliary57.boundaryBond X.1 (Y.1 : Set Site) hd'
  have hf : Function.Injective f := fun _ _ h =>
    Auxiliary57.boundary_pair_injective _ _ hd' (congrArg Subtype.val h)
  let g (e : Bond) := if e ∈ contact X.1 Y.1 then bondRate L e else 0
  calc
    _ = ∑' e : Bond, g e := by
      rw [tsum_eq_sum (s := box L A), ← Finset.sum_coe_sort (box L A) g]; intro e he; unfold g; split
      · next h =>
        obtain ⟨x,hx,_,_,_,hx',_⟩ := h; exact le_antisymm (le_of_not_gt fun hr => he
          ((Auxiliary218.finite_bonds L A.1.finite_toSet).mem_toFinset.mpr ⟨hr,x,hx',hs hx⟩)) (Auxiliary631.bondRate_nonneg _ _)
      · rfl
    _ = ∑' p, g (f p) := by
      symm; apply Function.Injective.tsum_eq hf; apply Function.support_subset_iff'.mpr
      intro e he; unfold g; split
      · next h =>
        obtain ⟨u,hu,v,hv,hn,h₁,h₂⟩ := h
        exact (he ⟨(⟨u,hu⟩,⟨v,hv⟩),Subtype.ext ((Sym2.mem_and_mem_iff hn).mp ⟨h₁,h₂⟩).symm⟩).elim
      · rfl
    _ = _ := by
      rw [rate, Auxiliary57.mergeRate_toReal_eq_tsum, tsum_fintype, Fintype.sum_prod_type, tsum_fintype]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [tsum_fintype]
      exact Finset.sum_congr rfl fun v _ => ite_eq_left ⟨u,u.2,v,v.2,fun h => Finset.disjoint_left.mp hd u.2 (h ▸ v.2),
          Sym2.mem_mk_left ..,Sym2.mem_mk_right ..⟩
abbrev jump (A : Shape) (p : Shape × Shape) := ((if dst p = A then 1 else 0 : ℝ) - (if p.1 = A then 1 else 0))
abbrev W (L : ℕ) (b : ℝ≥0) (p : Shape × Shape) := (rate L p.1 p.2).toReal * (Auxiliary93.shapeProb L b p.1.1 p.2.1).toReal
theorem joint_lattice_deriv (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A D : Shape) : ∃ r : ℝ, HasDerivWithinAt (fun x : ℝ => J L s x.toNNReal A D) r (Ici (s : ℝ)) b ∧
      HasSum (fun p => jump A p * W L b p * J L s b p.1 D) r := by
  refine ⟨_, box_deriv L hs A (event_meas A D) (fun p q h h' =>
    event_det A D p q fun i hi => ⟨congrFun h i,h' i hi⟩), ?_⟩
  apply (hasSum_sum (s := Finset.univ) (fun e _ =>
    (step_sum hs hb A D (e : box L A)).mul_left (bondRate L e))).congr_fun
  rintro ⟨X,Y⟩; by_cases hz : jump A (X,Y) = 0
  · simp only [jump] at hz ⊢
    simp [hz]
  have hsx : X.1 ⊆ A.1 := by
    unfold jump at hz; by_cases h : dst (X,Y) = A
    · rw [← h]; exact Finset.subset_union_left
    by_cases h' : X = A
    · exact h' ▸ Finset.Subset.refl _
    simp [h,h'] at hz
  by_cases hd : Disjoint X.1 Y.1
  · have hm (e : Bond) : (coupling L s b).real (step e D (X,Y)) =
        if e ∈ contact X.1 Y.1 then J L s b X D * (Auxiliary93.shapeProb L b X.1 Y.1).toReal else 0 := by
      split_ifs with h
      · have he : step e D (X,Y) = event X D ∩ present ⁻¹' atom ∅ Y := by
          ext q; simp [step,h,hd]
        rw [measureReal_def, he, event_ext hs L X Y D hd, ENNReal.toReal_mul]; rfl
      · simp [show step e D (X,Y) = ∅ by ext; simp [step,h]]
    rw [W, ← rate_box L A X Y hsx hd, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [hm]; simp only [jump]; split_ifs <;> ring
  · rw [W, Auxiliary93.shapeProb_eq_zero (fun h => hd h.symm : ¬ Disjoint Y.1 X.1)]
    simp [show ∀ e, step e D (X,Y) = ∅ by intro e; ext; simp [step,hd]]
/-- Completing the square: gain minus half the merger loss. -/
theorem complete_square (a b c : ℂ) : (conj a * b).re - ‖c - a - b‖ ^ 2 / 2 = (conj c * (a + b)).re - (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) / 2 := by
  have h : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [h, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring
abbrev prob (L : ℕ) (b : ℝ≥0) (A : Shape) := Auxiliary93.shapeProb L b ∅ A.1
theorem mass_eq (hb : (b : ℝ≥0∞) < criticalIntensity L) (ha : Auxiliary77.covariant a) (A : Shape) : mass L b a A = if a A = 0 then prob L b A else 0 := by
  have z (B : Shape) (h : a B ≠ 0) : weight L b a B = 0 := Auxiliary77.weight_zero hb ha B (fun he => h (Auxiliary77.anchor_eq_zero ha he))
  split_ifs with h
  · have hs := Auxiliary153.shape_sum hb a (fun B => if B = A then 1 else 0)
    rw [tsum_eq_single A, tsum_eq_single A (f := fun B => (B.1.card : ℝ≥0∞) * Auxiliary93.shapeProb L b ∅ B.1 * (if B = A then 1 else 0))] at hs
    · rw [tsum_eq_single (0 : Site)] at hs
      · simp only [Auxiliary77.shift_zero, ite_true, mul_one] at hs
        have hχ := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
        have hv := congrArg (fun x => x * n A * susceptibility L b) hs
        rw [mul_assoc (rawWeight ..), ENNReal.div_mul_cancel (nz A) (nfin A), mul_one,
          mul_right_comm _ (n A), ENNReal.div_mul_cancel hχ (susceptibility_lt_top hb).ne] at hv
        have hE : mass L b a A * n A ^ 2 = prob L b A * n A ^ 2 := by
          rw [mass_n hb,hv,pow_two]; unfold n prob; ac_rfl
        exact (ENNReal.mul_div_cancel_right (pow_ne_zero 2 (nz A)) (ENNReal.pow_ne_top (nfin A))
          (a := mass L b a A)).symm.trans (by rw [hE, ENNReal.mul_div_cancel_right (pow_ne_zero 2 (nz A)) (ENNReal.pow_ne_top (nfin A))])
      · intro i hi; exact ite_eq_right fun he => hi (by simpa [ha A i] using congrArg a he)
    · intro B hB; simp [hB]
    intro B hB; by_cases h0 : a B = 0
    · have hez : ∀ i, shift B i ≠ A := by
        intro i he; have hi : i = 0 := by simpa [ha B i,h0,h] using congrArg a he
        exact hB (by simpa [hi] using he)
      simp [hez]
    have hr := z B h0
    rw [weight, ENNReal.toReal_eq_zero_iff] at hr
    rw [hr.resolve_right (Auxiliary77.rawWeight_ne_top hb a B),zero_mul]
  simp [mass,z A h]
abbrev subs (A : Shape) := A.1.powerset.subtype Finset.Nonempty
abbrev total (L : ℕ) (s b : ℝ≥0) (g : Shape → ℂ) (A : Shape) := ∑' D, (J L s b A D : ℂ) * g D
theorem total_sub (L : ℕ) (s b : ℝ≥0) (g : Shape → ℂ) {A X : Shape} (hs : X.1 ⊆ A.1) : total L s b g X = ∑ D ∈ subs A, (J L s b X D : ℂ) * g D := by
  refine tsum_eq_sum fun D hD => ?_
  have hd : ¬D.1 ⊆ X.1 := fun h => hD (by simpa [subs] using h.trans hs)
  simp [J, show event X D = ∅ by ext; simp [event,hd]]
theorem total_deriv (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Shape) (g : Shape → ℂ) : ∃ r : ℂ, HasDerivWithinAt (fun x : ℝ => total L s x.toNNReal g A) r (Ici (s : ℝ)) b ∧
      HasSum (fun p => ((jump A p * W L b p : ℝ) : ℂ) * total L s b g p.1) r := by
  choose r hr hr' using joint_lattice_deriv hs hb A
  have hd := HasDerivWithinAt.fun_sum (u := subs A) fun D _ => (hr D).ofReal_comp.mul_const (g D)
  refine ⟨_, hd.congr (fun _ _ => total_sub L s _ g (Finset.Subset.refl A.1)) (total_sub L s _ g (Finset.Subset.refl A.1)), ?_⟩
  apply (hasSum_sum (s := subs A) fun D _ => (Complex.hasSum_ofReal.mpr (hr' D)).mul_right (g D)).congr_fun
  rintro ⟨X,Y⟩; by_cases hz : jump A (X,Y) = 0
  · simp [hz]
  have hsx : X.1 ⊆ A.1 := by
    by_cases h : dst (X,Y) = A
    · rw [← h]; exact Finset.subset_union_left
    by_cases h' : X = A
    · exact h' ▸ Finset.Subset.refl _
    simp [jump,h,h'] at hz
  rw [total_sub L s b g hsx, Finset.mul_sum]; simp [mul_assoc]
abbrev size (A : Shape) : ℂ := A.1.card
theorem coeff_eq (L : ℕ) (s b : ℝ≥0) (A D : Shape) : coeff L s b A D = D.1.card / (A.1.card : ℝ) * J L s b A D / (prob L b A).toReal := by
  have he (A : Shape) (ω : Config) : occurs A ω ↔ ω ∈ atom ∅ A := Auxiliary150.atom_empty_iff.symm
  simp only [coeff,he]; rfl
theorem J_zero (hs : s ≤ b) {A : Shape} (hz : (prob L b A).toReal = 0) (D : Shape) : J L s b A D = 0 := by
  have hp : prob L b A = 0 := by
    rw [ENNReal.toReal_eq_zero_iff] at hz; exact hz.resolve_right (measure_ne_top _ _)
  have h : coupling L s b (event A D) ≤ prob L b A := by
    change _ ≤ percolationMeasure L b (atom ∅ A)
    rw [← Auxiliary120.map_present L hs, Measure.map_apply Auxiliary120.measurable_present (atom_measurable _ _)]
    exact measure_mono fun _ h => h.1
  simp [J,measureReal_def,le_bot_iff.mp (h.trans_eq hp)]
theorem total_eq (hs : s ≤ b) (L : ℕ) (f : Shape → ℂ) (A : Shape) : total L s b (fun X => size X * f X) A = ((prob L b A).toReal : ℂ) * (size A * back L s b f A) := by
  rw [total,back, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun D => ?_; rw [coeff_eq]
  by_cases hz : (prob L b A).toReal = 0
  · simp [hz,J_zero hs hz]
  have ha : (A.1.card : ℂ) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
  have hp : ((prob L b A).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  simp only [size,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]; field_simp
abbrev avg (L : ℕ) (s b : ℝ≥0) := ∀ A, 0 < percolationMeasure L b {ω | occurs A ω} → Summable (coeff L s b A) ∧ (∑' D, coeff L s b A D) = 1 ∧ (∀ D, 0 ≤ coeff L s b A D)
theorem total_one (hs : s ≤ b) (hc : avg L s b) (A : Shape) : total L s b size A = ((prob L b A).toReal : ℂ) * size A := by
  have h := total_eq hs L (fun _ => 1) A
  simp only [mul_one,back,← Complex.ofReal_tsum] at h
  by_cases h₀ : percolationMeasure L b {ω | occurs A ω} = 0
  · have hz : prob L b A = 0 := by
      change percolationMeasure L b (atom ∅ A) = 0
      rw [show atom ∅ A = {ω | occurs A ω} from Set.ext fun _ => Auxiliary150.atom_empty_iff,h₀]
    simp [hz] at h ⊢; exact h
  rw [(hc _ (pos_iff_ne_zero.mpr h₀)).2.1,Complex.ofReal_one,mul_one] at h; exact h
theorem prob_deriv (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hc : ∀ t, s ≤ t → (t : ℝ≥0∞) < criticalIntensity L → avg L s t) (A : Shape) :
    ∃ r : ℝ, HasDerivWithinAt (fun x : ℝ => (prob L x.toNNReal A).toReal * A.1.card) r (Ici (s : ℝ)) b ∧
      HasSum (fun p => jump A p * W L b p * ((prob L b p.1).toReal * p.1.1.card)) r := by
  obtain ⟨r,hd,hg⟩ := total_deriv hs hb A size; have he : ∀ᶠ x : ℝ in 𝓝[Ici (s : ℝ)] b,
      (prob L x.toNNReal A).toReal * A.1.card = (total L s x.toNNReal size A).re := by
    have hh : ∀ᶠ x : ℝ in 𝓝 (b : ℝ), (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.eventually (gt_mem_nhds (by simpa using hb))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hh] with x hx h
    have hx' : s ≤ x.toNNReal := by simpa using Real.toNNReal_le_toNNReal (show (s : ℝ) ≤ x from hx)
    rw [total_one hx' (hc _ hx' h)]; simp [size]
  refine ⟨r.re, (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd).congr_of_eventuallyEq he
    (he.self_of_nhdsWithin (show (b : ℝ) ∈ Ici (s : ℝ) from hs)), ?_⟩
  apply (Complex.reCLM.hasSum hg).congr_fun; intro p; rw [total_one hs (hc b hs hb)]; simp [size]
open Auxiliary77 (covariant shift_shift shift_zero rep)
abbrev AB := Shape × Shape
abbrev move (p : AB) (z : Site) := (shift p.1 z, shift p.2 z)
abbrev R (L : ℕ) (b : ℝ≥0) (p : AB) := W L b p * (prob L b p.1).toReal
abbrev Q (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (p : AB) := (pair L b a p.1 p.2).toReal
abbrev d (p : AB) : ℝ := p.1.1.card + (p.2.1.card : ℝ)
theorem dst_move (p : AB) (z : Site) : dst (move p z) = shift (dst p) z := Subtype.ext (Finset.map_union ..).symm
theorem Rmove (L : ℕ) (b : ℝ≥0) (p : AB) (z : Site) : R L b (move p z) = R L b p := by
  have h := Auxiliary93.shapeProb_shift L b ∅ p.1.1 z
  rw [Finset.image_empty] at h
  simp only [R, W, prob, rate, Auxiliary153.shift_image, Finset.coe_image, Auxiliary45.mergeRate_shift, Auxiliary93.shapeProb_shift,h]
theorem Rswap (hL : 1 ≤ L) (b : ℝ≥0) (p : AB) : R L b p.swap = R L b p := by
  have h := congrArg ENNReal.toReal (Auxiliary93.pair_prob_swap hL b p.2.1 p.1.1)
  simp only [ENNReal.toReal_mul] at h
  simp only [R, W, prob, rate, Prod.fst_swap, Prod.snd_swap, Auxiliary45.mergeRate_symm L p.2.1 p.1.1,
    mul_assoc, mul_comm (Auxiliary93.shapeProb L b p.1.1 _).toReal (Auxiliary93.shapeProb L b ∅ _).toReal,
    mul_comm (Auxiliary93.shapeProb L b p.2.1 _).toReal (Auxiliary93.shapeProb L b ∅ _).toReal,h]
theorem Qval (hb : (b : ℝ≥0∞) < criticalIntensity L) (ha : covariant a) (p : AB) : Q L b a p = if a p.1 = 0 then R L b p else 0 := by
  rcases p with ⟨X,Y⟩
  have he : pair L b a X Y = mass L b a X * (rate L X Y * Auxiliary93.shapeProb L b X.1 Y.1) := by
    by_cases h : Disjoint Y.1 X.1
    · have hne : X ≠ Y := by rintro rfl; obtain ⟨x,hx⟩ := X.2; exact Finset.disjoint_left.mp h hx hx
      have hh := Auxiliary150.joint_atom L b (A := X) (n := 0) (B := fun _ => Y) (by simpa [Auxiliary150.pathUnion] using h)
      simp only [Auxiliary150.pathAtoms, iInter_const] at hh
      rw [pair,ite_eq_right hne,both,hh,← mul_assoc,mul_right_comm _ (percolationMeasure L b _)]
      by_cases hp : percolationMeasure L b (atom ∅ X) = 0
      · change prob L b X = 0 at hp; rw [mass_eq hb ha,hp]; simp
      rw [ENNReal.mul_div_cancel_right hp (measure_ne_top _ _),mul_assoc]; rfl
    rcases pair_eq L b a X Y with he|he
    · exact he
    rw [he,Auxiliary93.shapeProb_eq_zero h]; simp
  simp only [Q,he,mass_eq hb ha,R,W]; split <;> simp [ENNReal.toReal_mul,mul_comm]
def changeRoot (ha : covariant a) (g : AB → Shape) (hg : ∀ p z, g (move p z) = shift (g p) z) : Equiv.Perm AB := let F (p : AB) := move p (-(a p.1 + a (g p)))
  let h : Function.Involutive F := by
    intro p; simp only [F, hg, move, ha _ _, shift_shift]
    rw [show -(a p.1 + a (g p)) + -((a p.1 + -(a p.1 + a (g p))) + (a (g p) + -(a p.1 + a (g p)))) = 0 by abel]
    simp
  ⟨F,F,h,h⟩
abbrev Cov (k : freq) (f : Shape → ℂ) := ∀ A z, f (shift A z) = mFourier z k * f A
def tr (z : Site) : Equiv.Perm Shape := ⟨fun A => shift A z,fun A => shift A (-z),fun A => by simp [shift_shift],fun A => by simp [shift_shift]⟩
theorem atom_tr (z : Site) (ω : Bond → Bool) (A : Shape) : shiftConfig z ω ∈ atom ∅ (shift A z) ↔ ω ∈ atom ∅ A := by
  simpa only [Finset.map_empty] using Auxiliary150.atom_shift shift (fun _ _ => rfl) ∅ A ω z
theorem cov_back {k : freq} {f : Shape → ℂ} (hf : Cov k f) (L : ℕ) (s b : ℝ≥0) : Cov k (back L s b f) := by
  intro A z; unfold back; rw [← (tr z).tsum_eq, ← tsum_mul_left]; apply tsum_congr; intro D
  have hj : J L s b (shift A z) (shift D z) = J L s b A D := by
    have hm := (measurePreserving_shiftConfig L s z).prod (measurePreserving_shiftConfig L (b - s) z)
    rw [J, measureReal_def, coupling, ← hm.measure_preimage (event_meas _ _).nullMeasurableSet]
    congr 2
    ext p; have he : present (shiftConfig z p.1,shiftConfig z p.2) = shiftConfig z (present p) := by
      funext i; obtain ⟨i,rfl⟩ := (bondTranslate z).surjective i
      simp [present,shiftConfig_apply_bondTranslate]
    change (present (shiftConfig z p.1,shiftConfig z p.2) ∈ atom ∅ (shift A z) ∧
      shiftConfig z p.1 ∈ atom ∅ (shift D z) ∧ (shift D z).1 ⊆ (shift A z).1) ↔ _
    rw [he,atom_tr,atom_tr]; simp [shift,event]
  have hp := Auxiliary93.shapeProb_shift L b ∅ A.1 z
  rw [Finset.image_empty, ← Auxiliary153.shift_image] at hp; change _ * f (shift D z) = _
  simp only [tr, Equiv.coe_fn_mk, coeff_eq, hj, prob, hp, hf _ _]; simp [shift,mul_left_comm]
theorem plus_shift (L : ℕ) (s t : ℝ≥0) (q : ℝ) (P : Shape → Prop) (hP : ∀ A z, P (shift A z) ↔ P A) (A C : Shape) (z : Site) : let D (A : Shape) := attachRate L s 1 A.1
    plusR L s t D q P (shift A z) (shift C z) = plusR L s t D q P A C := by
  intro D; have ha (b : ℝ≥0) (X : Shape) : attachRate L b 1 (shift X z).1 = attachRate L b 1 X.1 :=
    by rw [Auxiliary153.shift_image,Auxiliary149.attach_one_shift]
  unfold plusR
  rw [show D (shift A z) = D A from ha s A,show D (shift C z) = D C from ha s C, ha t C]
  split <;> [skip;rfl]
  rw [← (Equiv.addRight z).tsum_eq]; apply tsum_congr; intro u; rw [← (Equiv.addRight z).tsum_eq]
  apply tsum_congr; intro v; simp only [Equiv.coe_addRight,Auxiliary77.attach_shift]; let U := A.1 ∪ C.1
  let V := (shift A z).1 ∪ (shift C z).1
  let e := (shiftConfig z).prodCongr (shiftConfig z)
  have hm := (measurePreserving_shiftConfig L s z).prod (measurePreserving_shiftConfig L (t - s) z)
  suffices h : coupling L s t {p | Auxiliary153.good D q V P (u+z) (v+z) p} = coupling L s t {p | Auxiliary153.good D q U P u v p} by rw [h]
  conv_lhs => rw [coupling, ← hm.map_eq]; change Measure.map e _ _; rw [e.measurableEmbedding.map_apply]
  congr 1; ext p
  have hl (B : Shape) : Auxiliary153.live D q V (shiftConfig z p.1) (shift B z) ↔ Auxiliary153.live D q U p.1 B := by
    have hh := Auxiliary150.atom_shift shift (fun _ _ => rfl) U B p.1 z
    rw [show U.map (Equiv.addRight z).toEmbedding = V from Finset.map_union ..] at hh
    exact and_congr hh (by rw [show D (shift B z) = D B from ha s B])
  have he (B E : Shape) : Auxiliary153.edge D q V (e p) (shift B z) (shift E z) ↔ Auxiliary153.edge D q U p B E :=
    and_congr (hl B) (and_congr (hl E) (Auxiliary150.hit_iff_contact.trans
      ((Auxiliary150.contact_shift shift (fun _ _ => rfl) B E p.2 z).trans Auxiliary150.hit_iff_contact.symm)))
  change Auxiliary153.good _ _ _ _ _ _ (e p) ↔ Auxiliary153.good _ _ _ _ _ _ p; unfold Auxiliary153.good
  rw [← (tr z).exists_congr_right]; apply exists_congr; intro B; rw [← (tr z).exists_congr_right]
  apply exists_congr; intro E; have hm' := Auxiliary150.shift_mem shift (fun _ _ => rfl)
  simp only [tr,Equiv.coe_fn_mk,hm',show (e p).1 = shiftConfig z p.1 from rfl,hl,hP]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ⟨?_,Relation.ReflTransGen.lift (tr z) (fun X Y => (he X Y).mpr) _ _⟩
  intro h
  simpa [Function.onFun,tr,shift_shift] using Relation.ReflTransGen.lift (p := Auxiliary153.edge D q U p) (tr z).symm
    (fun X Y hxy => (he ((tr z).symm X) ((tr z).symm Y)).mp (by simpa [tr,shift_shift] using hxy)) _ _ h
theorem cov_op (L : ℕ) (s t : ℝ≥0) (q : ℝ) (P : Shape → Prop) (hP : ∀ A z, P (shift A z) ↔ P A) (a : Shape → Site) (k : freq) (v : Shape → ℂ) : Cov k (Auxiliary77.operate (weight L t a)
      (kernel L t k (plusR L s t (fun A => attachRate L s 1 A.1) q P)) v) := by
  intro X z; unfold Auxiliary77.operate; rw [← tsum_mul_left]; refine tsum_congr fun C => ?_
  let f := plusR L s t (fun A => attachRate L s 1 A.1) q P
  have hk : kernel L t k f (shift X z) C = mFourier z k * kernel L t k f X C := by
    rw [kernel,kernel,← mul_div_assoc,show (shift X z).1.card = X.1.card by simp [shift]]; congr 1
    rw [← (Equiv.addRight z).tsum_eq,← tsum_mul_left]; apply tsum_congr; intro y
    rw [Equiv.coe_addRight,← shift_shift,mFourier_add,show f (shift X z) (shift (shift C y) z) = f X (shift C y) from plus_shift L s t q P hP X _ z]
    ring
  change _ * kernel L t k f (shift X z) C * _ = _; rw [hk]; ring
theorem sq_rule {S : Set ℝ} {x r C : ℝ} {u : ℝ → ℝ} {V H : ℝ → ℂ} {w : ℂ} (hu : HasDerivWithinAt u r S x) (hv : HasDerivWithinAt V w S x) (hx : x ∈ S)
    (hs : UniqueDiffWithinAt ℝ S x) (he : ∀ᶠ y in 𝓝[S] x, V y = (u y : ℂ) * H y ∧ ‖H y‖ ≤ C)
    (hz : u x = 0 → r = 0) :
    HasDerivWithinAt (fun y => u y * ‖H y‖ ^ 2) (2 * (conj (H x) * w).re - r * ‖H x‖ ^ 2) S x := by
  by_cases h : u x = 0
  · have hr := hz h; subst r
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hu
    have he' := he.filter_mono (nhdsWithin_mono x (sdiff_subset (t := {x})))
    have hw : w = 0 := by
      apply hs.eq_deriv _ hv; rw [hasDerivWithinAt_iff_tendsto_slope]
      refine (ht.zero_smul_isBoundedUnder_le (g := H) ⟨C,he'.mono fun _ hy => hy.2⟩).congr' ?_
      filter_upwards [he'] with y hy
      simp [slope, hy.1,(he.self_of_nhdsWithin hx).1,h,Complex.real_smul,mul_assoc]
    simp only [hw,mul_zero,Complex.zero_re,zero_mul,sub_zero]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (ht.zero_mul_isBoundedUnder_le (g := fun y => ‖H y‖ ^ 2) ⟨C^2,?_⟩).congr' ?_
    · apply he'.mono; intro y hy
      change ‖‖H y‖ ^ 2‖ ≤ C^2
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖H y‖)] using pow_le_pow_left₀ (norm_nonneg _) hy.2 2
    exact Eventually.of_forall fun y => by simp [slope,h,mul_assoc]
  have hD : DifferentiableWithinAt ℝ H S x := by
    apply (hv.differentiableWithinAt.div hu.ofReal_comp.differentiableWithinAt (Complex.ofReal_ne_zero.mpr h)).congr_of_eventuallyEq
    · filter_upwards [he, hu.continuousWithinAt.eventually_ne h] with y hy hy'
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hy')).mpr (by rw [hy.1,mul_comm])
    · exact (eq_div_iff (Complex.ofReal_ne_zero.mpr h)).mpr (by rw [(he.self_of_nhdsWithin hx).1,mul_comm])
  have hw := hs.eq_deriv _ hv (((hu.ofReal_comp).mul hD.hasDerivWithinAt).congr_of_eventuallyEq
    (he.mono fun _ hy => hy.1) (he.self_of_nhdsWithin hx).1)
  convert hu.mul hD.hasDerivWithinAt.norm_sq using 1
  rw [hw]; simp [Complex.sq_norm, Complex.normSq_apply]; ring
abbrev X (k : freq) (A : Shape) := fourierMark k A.1
abbrev vol (A : Shape) : ℝ := A.1.card
abbrev P (L : ℕ) (b : ℝ≥0) (A : Shape) := (prob L b A).toReal
abbrev F (L : ℕ) (s b : ℝ≥0) (f : Shape → ℂ) (k : freq) (z : ℂ) (A : Shape) := size A * (back L s b f A - z * X k A)
variable {k : freq} {f : Shape → ℂ}
structure Data (L : ℕ) (s : ℝ≥0) (a : Shape → Site) (f : Shape → ℂ) (k : freq) : Prop where
  hL : 1 ≤ L
  hpos : 0 < s
  ha : covariant a
  hf : ∀ A, ‖f A‖ ≤ 1
  cov : Cov k f
  av : ∀ u t : ℝ≥0, u ≤ t → (t : ℝ≥0∞) < criticalIntensity L → avg L u t
  fixX : ∀ t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) < criticalIntensity L → ∀ A, 0 < prob L t A → back L s t (X k) A = X k A
theorem Fbound (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : ℂ) (A : Shape) : ‖F L s b f k z A‖ ≤ vol A * (1 + ‖z‖) := by
  rw [F,size,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
    (bounded_back D.hf (D.av s b hs hb) A) (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le k _)))) (by positivity)
theorem FCov (D : Data L s a f k) (b : ℝ≥0) (z : ℂ) : Cov k (F L s b f k z) := by
  intro A y
  simp only [F,X,Auxiliary77.mark_translate,cov_back D.cov L s b A y,show size (shift A y) = size A by simp [size,shift]]; ring
theorem probD (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Shape) : ∃ r, HasDerivAt (fun x : ℝ => P L x.toNNReal A) r b ∧ (P L b A = 0 → r = 0) ∧
      HasSum (fun p => jump A p * R L b p * vol p.1 / vol A) r := by
  obtain ⟨r,hr,hr'⟩ := prob_deriv (show (0 : ℝ≥0) ≤ b from bot_le) hb (D.av 0) A
  have hv : vol A ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
  have h : HasDerivAt (fun x : ℝ => P L x.toNNReal A) (r / vol A) b := by
    simpa only [P,vol,mul_div_cancel_right₀ _ hv] using
      (hr.hasDerivAt (Ici_mem_nhds (show ((0 : ℝ≥0) : ℝ) < b from D.hpos.trans_le hs))).div_const (vol A)
  refine ⟨_,h,fun hz => IsLocalMin.hasDerivAt_eq_zero ?_ h, (hr'.div_const (vol A)).congr_fun fun p => ?_⟩
  · exact Eventually.of_forall fun x => by simp [hz]
  · simp only [R,vol,mul_assoc]
abbrev T (H : Shape → ℂ) (A B : Shape) := 2 * (conj (H A) * H B).re - vol B / vol A * ‖H A‖ ^ 2
abbrev eTerm (D : Shape → Site) (L : ℕ) (s : ℝ≥0) (f : Shape → ℂ) (k : freq) (z : ℂ) (A : Shape) (x : ℝ) := (mass L x.toNNReal D A).toReal * ‖F L s x.toNNReal f k z A‖ ^ 2
theorem single (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : ℂ) (A : Shape) : ∃ r, HasDerivWithinAt (eTerm a L s f k z A) r (Ici (s : ℝ)) b ∧
      HasSum (fun p => if a A = 0 then jump A p * R L b p * T (F L s b f k z) A p.1 else 0) r := by
  obtain ⟨r,hr,hz,hr'⟩ := probD D hs hb A
  let V (b : ℝ≥0) (B : Shape) := total L s b (fun X => size X * f X) B - z * total L s b (fun A => size A * X k A) B
  have he (t : ℝ≥0) (ht : s ≤ t) (ht' : (t : ℝ≥0∞) < criticalIntensity L) (B : Shape) : V t B = (P L t B : ℂ) * F L s t f k z B := by
    simp only [V,total_eq ht,F,P]; by_cases h : prob L t B = 0
    · simp [h]
    rw [D.fixX t ht ht' B (pos_iff_ne_zero.mpr h)]; ring
  obtain ⟨w,hw,hw'⟩ := total_deriv hs hb A (fun A => size A * f A)
  obtain ⟨v,hv,hv'⟩ := total_deriv hs hb A (fun A => size A * X k A)
  have hh : ∀ᶠ x : ℝ in 𝓝[Ici (s : ℝ)] b, s ≤ x.toNNReal ∧ (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have ht : ∀ᶠ x : ℝ in 𝓝 (b : ℝ), (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.eventually (gt_mem_nhds (by simpa using hb))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with x hx hx'
    exact ⟨by simpa using Real.toNNReal_le_toNNReal (show (s : ℝ) ≤ x from hx),hx'⟩
  have hD := sq_rule (H := fun x => F L s x.toNNReal f k z A) hr.hasDerivWithinAt
    (hw.sub (hv.const_mul z)) (show (b : ℝ) ∈ Ici (s : ℝ) from hs) (uniqueDiffOn_Ici _ _ hs)
    (hh.mono fun x h => ⟨he _ h.1 h.2 A,Fbound D h.1 h.2 z A⟩) (by simpa using hz)
  by_cases h : a A = 0
  · refine ⟨_,hD.congr_of_eventuallyEq (hh.mono fun x hx => ?_) ?_, ?_⟩
    · simp [eTerm,mass_eq hx.2 D.ha,h,P]
    · simp [eTerm,mass_eq hb D.ha,h,P]
    simp only [Real.toNNReal_coe]
    refine (((Complex.reCLM.hasSum ((hw'.sub (hv'.mul_left z)).mul_left
      (conj (F L s b f k z A)))).mul_left 2).sub (hr'.mul_right (‖F L s b f k z A‖^2))).congr_fun fun p => ?_
    have hvv := he b hs hb p.1
    dsimp only [V] at hvv; rw [ite_eq_left h, mul_left_comm z, ← mul_sub, hvv]
    simp [T,R,P,Complex.mul_re,Complex.mul_im]; ring
  refine ⟨0,(hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq (hh.mono fun x hx => ?_) ?_, ?_⟩
  · simp [eTerm,mass_eq hx.2 D.ha,h]
  · simp [eTerm,mass_eq hb D.ha,h]
  · simp [h]
theorem Tinvar {H : Shape → ℂ} (h : Cov k H) (A B : Shape) (z : Site) : T H (shift A z) (shift B z) = T H A B := by
  have he : conj (mFourier z k) * mFourier z k = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]; rfl
  have hn : ‖mFourier z k‖ = 1 := by
    have hh := congrArg norm he
    rw [norm_mul,RCLike.norm_conj,norm_one] at hh; nlinarith [norm_nonneg (mFourier z k)]
  simp only [T,h _ _,norm_mul,hn,one_mul,map_mul,mul_mul_mul_comm (conj (mFourier z k)) _ (mFourier z k),he]
  simp [vol,shift]
abbrev inc (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (H : Shape → ℂ) (p : AB) := Q L b a p * T H (dst p) p.1
abbrev out (L : ℕ) (b : ℝ≥0) (a : Shape → Site) (H : Shape → ℂ) (p : AB) := Q L b a p * T H p.1 p.1
abbrev fiber (g : AB → Shape) (w : AB → ℝ) (A : Shape) (p : AB) := if g p = A then w p else 0
theorem reindex (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : ℂ) (A : Shape) (ho : Summable (out L b a (F L s b f k z))) :
    HasDerivWithinAt (eTerm a L s f k z A) ((∑' p, fiber (rep a ∘ dst) (inc L b a (F L s b f k z)) A p) -
      ∑' p, fiber Prod.fst (out L b a (F L s b f k z)) A p) (Ici (s : ℝ)) b := by
  let H := F L s b f k z
  have ht : Summable (fiber Prod.fst (out L b a H) A) := by
    exact (ho.indicator {p | p.1 = A}).congr fun p => by simp [fiber,Set.indicator,H]
  obtain ⟨r,hd,h⟩ := single D hs hb z A; apply hd.congr_deriv; rw [eq_sub_iff_add_eq,eq_comm]
  apply HasSum.tsum_eq; rw [← (changeRoot D.ha dst dst_move).hasSum_iff]
  apply (h.add ht.hasSum).congr_fun; intro p; let y := -(a p.1 + a (dst p))
  change fiber _ (inc L b a H) A (move p y) = _
  have hi : T H (dst (move p y)) (move p y).1 = T H (dst p) p.1 := by rw [dst_move]; exact Tinvar (FCov D b z) _ _ _
  have hj : a (move p y).1 = -a (dst p) := by change a (shift _ _) = _; rw [D.ha _ _]; dsimp [y]; abel
  simp only [fiber,inc,out,Function.comp_apply,Qval hb D.ha,Rmove,hj,neg_eq_zero]
  rw [hi,dst_move,Auxiliary77.rep_shift D.ha]
  have eq : (rep a (dst p) = A ∧ a (dst p) = 0) ↔ (dst p = A ∧ a A = 0) := by
    constructor
    · rintro ⟨rfl,h₀⟩; simp [rep,h₀]
    · rintro ⟨rfl,h₀⟩; simp [rep,h₀]
  simp only [ite_mul,zero_mul,← ite_and,eq]; by_cases he : p.1 = A
  · rw [← he]
    by_cases hy : dst p = p.1 <;> by_cases h₀ : a p.1 = 0 <;> simp [jump,hy,h₀,H]
  by_cases hy : dst p = A <;> by_cases h₀ : a A = 0 <;> simp [jump,he,hy,h₀,H]
end
end Auxiliary831
end Z6
