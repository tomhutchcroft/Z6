module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.BackwardAveragingFourierAdjointAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Evolution.AlternatingClusterKernel

/-! # Fourier adjointness of backward averaging -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary118

open Classical

open Auxiliary77 (rawWeight rep)
open Auxiliary52 (mass)

private abbrev Covariant (a : Shape → Site) := ∀ A z, a (shift A z) = a A + z
private abbrev normalized (a : Shape → Site) (A : Shape) := a A = 0

private theorem rooted_p (L : ℕ) (t : ℝ≥0) (A : Shape) :
    percolationMeasure L t {ω | cluster ω 0 = (A.1 : Set Site)} =
      if (0 : Site) ∈ A.1 then p L t A else 0 := by
  split_ifs with h
  · simp only [p, occurs_iff h]
  · have he : {ω | cluster ω 0 = (A.1 : Set Site)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω he => h ?_
      exact show (0 : Site) ∈ (A.1 : Set Site) from
        (show cluster ω 0 = (A.1 : Set Site) from he) ▸ mem_cluster_self ω 0
    rw [he, measure_empty]

-- A representative has one rooted translate for each of its sites.
private theorem weight_eq {L : ℕ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {a : Shape → Site} (ha : Covariant a) (A : Shape) :
    rawWeight L t a A = if normalized a A then m L t A else 0 := by
  split_ifs with hA
  · change a A = 0 at hA
    let T := fun x : Site => (shift A (-x)).1
    have hT : Function.Injective T := by
      intro x y h
      have he : shift A (-x) = shift A (-y) := Subtype.ext h
      simpa only [ha, add_right_inj, neg_inj] using congrArg a he
    rw [rawWeight, volumeBiased_eq_tsum ht, m]
    congr 1
    rw [tsum_eq_sum (s := A.1.image T), Finset.sum_image hT.injOn]
    · calc
        _ = ∑ _x ∈ A.1, p L t A * n A := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have h0 : (0 : Site) ∈ (shift A (-x)).1 := by
            simpa only [add_neg_cancel] using (mem_shift_iff A x (-x)).mpr hx
          have hr : rep a (shift A (-x)) = A := by
            change shift (shift A (-x)) (-a (shift A (-x))) = A
            rw [ha, hA, zero_add, neg_neg, shift_add, neg_add_cancel, shift_zero]
          rw [rooted_p L t (shift A (-x)), ite_eq_left h0, p_shift, finLift_coe,
            dite_eq_left (shift A (-x)).2, ite_eq_left hr, mul_one]
          simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, T, Finset.card_map, n]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold n; ac_rfl
    · intro C hC
      rw [finLift_coe]
      by_cases hn : C.Nonempty
      · let B : Shape := ⟨C, hn⟩
        rw [dite_eq_left hn]
        by_cases he : rep a B = A
        · have h0 : (0 : Site) ∉ B.1 := by
            intro h
            apply hC
            refine Finset.mem_image.mpr ⟨-a B, ?_, ?_⟩
            · rw [← he]
              change -a B ∈ (shift B (-a B)).1
              simpa only [zero_add] using (mem_shift_iff B 0 (-a B)).mpr h
            · unfold T
              rw [← he, neg_neg]
              change (shift (shift B (-a B)) (a B)).1 = _
              rw [shift_add, neg_add_cancel, shift_zero]
          rw [rooted_p L t B, ite_eq_right h0, zero_mul]
        · rw [ite_eq_right he, mul_zero, mul_zero]
      · rw [dite_eq_right hn, mul_zero, mul_zero]
  · have hz := Auxiliary77.weight_zero ht ha A (fun he => hA (Auxiliary77.anchor_eq_zero ha he))
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (Auxiliary77.rawWeight_ne_top ht a A)

open scoped Pointwise in
private theorem eval_shift {k : UnitAddTorus (Fin 6)} {f : Set Site → ℂ}
    (hf : IsCovariant k f) (A : Shape) (z : Site) :
    f ((shift A z).1 : Set Site) = mFourier z k * f (A.1 : Set Site) := by
  rw [coe_shift, ← show z +ᵥ (A.1 : Set Site) = (· + z) '' (A.1 : Set Site) from by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z]]
  exact hf _ A.1.finite_toSet z

private theorem norm_shift {k : UnitAddTorus (Fin 6)} {f : Set Site → ℂ}
    (hf : IsCovariant k f) (A : Shape) (z : Site) :
    ‖f ((shift A z).1 : Set Site)‖ = ‖f (A.1 : Set Site)‖ := by
  rw [eval_shift hf, norm_mul, Auxiliary77.phase_norm, one_mul]

private theorem conj_mul_shift {k : UnitAddTorus (Fin 6)} {f g : Set Site → ℂ}
    (hf : IsCovariant k f) (hg : IsCovariant k g) (A D : Shape) (z : Site) :
    conj (f ((shift D z).1 : Set Site)) * g ((shift A z).1 : Set Site) =
      conj (f (D.1 : Set Site)) * g (A.1 : Set Site) := by
  rw [eval_shift hf, eval_shift hg, map_mul, mul_mul_mul_comm, ← mFourier_neg,
    ← mFourier_add, neg_add_cancel, mFourier_zero]
  exact one_mul _

private theorem weight_sq {L : ℕ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {k : UnitAddTorus (Fin 6)} {f : Set Site → ℂ} (hf : f ∈ clusterHilbert L t k)
    (a : Shape → Site) :
    (∑' A, rawWeight L t a A * ‖f (A.1 : Set Site)‖ₑ ^ 2) < ⊤ := by
  rw [Auxiliary77.rawWeight_test ht]
  convert hf.2 using 1
  rw [volumeBiased_eq_tsum ht, volumeBiased_eq_tsum ht]
  congr 1
  refine tsum_congr fun C => ?_
  by_cases h : C.Nonempty
  · rw [finLift_coe, dite_eq_left h, ← ofReal_norm]
    change _ * (_ * ENNReal.ofReal ‖f ((shift ⟨C,h⟩ (-a ⟨C,h⟩)).1 : Set Site)‖ ^ 2) = _
    rw [norm_shift hf.1, ofReal_norm]
    rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private def pairEquiv {a : Shape → Site} (ha : Covariant a) :
    ({A : Shape // normalized a A} × Shape) ≃ ({A : Shape // normalized a A} × Shape) :=
  let E : {A : Shape // normalized a A} × Shape → {A : Shape // normalized a A} × Shape := fun q =>
    (⟨shift q.2 (-a q.2), by unfold normalized; rw [ha, add_neg_cancel]⟩,
      shift q.1.1 (-a q.2))
  have h : Function.Involutive E := by
    rintro ⟨⟨A,hA⟩,D⟩
    change a A = 0 at hA
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [E]
      rw [ha, hA, zero_add, neg_neg, shift_add, neg_add_cancel, shift_zero]
    · dsimp only [E]
      rw [ha, hA, zero_add, neg_neg, shift_add, neg_add_cancel, shift_zero]
  ⟨E, E, h, h⟩

private noncomputable abbrev coeff (L : ℕ) (s t : ℝ≥0) (A D : Shape) : ℝ :=
  D.1.card / (A.1.card : ℝ) * (j L s t A D).toReal / (p L t A).toReal

private theorem averaging (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (A : Shape) (hA : 0 < p L t A) :
    Summable (coeff L s t A) ∧ (∑' D, coeff L s t A D) = 1 ∧
      (∀ D, 0 ≤ coeff L s t A D) ∧ ∀ k : UnitAddTorus (Fin 6),
        (∑' D, (coeff L s t A D : ℂ) * fourierMark k (D.1 : Set Site)) =
          fourierMark k (A.1 : Set Site) := by
  have hz (D : Shape) (h : D ∉ subs A) : coeff L s t A D = 0 := by
    simp [coeff, j_zero_of_not_subset L s t A D (mt (mem_subs A D).mpr h)]
  have hc : (A.1.card : ℝ) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
  have hp := ENNReal.toReal_ne_zero.mpr ⟨hA.ne', measure_ne_top _ _⟩
  refine ⟨summable_of_ne_finset_zero hz, ?_, fun D => by unfold coeff; positivity, ?_⟩
  · rw [tsum_eq_sum hz]
    have h := partition_expectation L hst A (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul] at h
    calc
      _ = (∑ D ∈ subs A, (j L s t A D).toReal * D.1.card) / A.1.card / (p L t A).toReal := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun D _ => by unfold coeff; ring
      _ = 1 := by rw [h]; field_simp
  · intro k
    rw [tsum_eq_sum (s := subs A) (fun D h => by rw [hz D h, Complex.ofReal_zero, zero_mul])]
    have h := partition_expectation L hst A (fun x => mFourier x k)
    simp only [Complex.real_smul] at h
    have hm (D : Shape) : fourierMark k (D.1 : Set Site) =
        (D.1.card : ℂ)⁻¹ * ∑ x ∈ D.1, mFourier x k := by
      simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast, Complex.ofReal_natCast, Finset.tsum_subtype' D.1 (fun x => mFourier x k)]
    calc
      _ = (∑ D ∈ subs A, ((j L s t A D).toReal : ℂ) * ∑ x ∈ D.1, mFourier x k) /
          A.1.card / ((p L t A).toReal : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun D _ => ?_
        have hd : (D.1.card : ℂ) ≠ 0 := by exact_mod_cast D.2.card_pos.ne'
        rw [hm]
        simp only [coeff, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
        field_simp
      _ = _ := by
        have hp' : ((p L t A).toReal : ℂ) ≠ 0 := by exact_mod_cast hp
        rw [h, hm]
        field_simp

private def shiftEquiv (z : Site) : Shape ≃ Shape where
  toFun A := shift A z
  invFun A := shift A (-z)
  left_inv A := by simp only [shift_add, add_neg_cancel, shift_zero]
  right_inv A := by simp only [shift_add, neg_add_cancel, shift_zero]

private theorem row_shift {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (D : Shape) (hD : p L s D ≠ 0)
    (A : Shape) (z : Site) :
    Auxiliary52.row L s t (shift D z).1 {((shift A z).1 : Set Site)} =
      Auxiliary52.row L s t D.1 {(A.1 : Set Site)} := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hd : m L s D ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨mul_ne_zero (mul_ne_zero (n_ne_zero D) (n_ne_zero D)) hD, (susceptibility_lt_top hs).ne⟩
  have hm : m L s (shift D z) = m L s D := by
    rw [m, m, p_shift]
    simp only [n, Finset.card_map]
  apply (ENNReal.mul_right_inj hd (m_finite L s D)).mp
  have h := joint_shift L s t A D z
  rwa [joint_eq_row L hst ht, joint_eq_row L hst ht, hm] at h

private theorem row_integrable_from_mean {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hmean : ∀ F : Set Site → ℝ≥0∞, Measurable F →
      volumeBiased L s (finLift (Auxiliary52.posOp L s t F)) = volumeBiased L t F)
    {k : UnitAddTorus (Fin 6)} {g : Set Site → ℂ} (hg : g ∈ clusterHilbert L t k)
    (D : Shape) (hD : p L s D ≠ 0) :
    Integrable g (Auxiliary52.row L s t D.1) := by
  let G := finLift (fun B : Finset Site => ‖g (B : Set Site)‖ₑ ^ 2)
  have hmG : Measurable G := Auxiliary52.meas_finLift _
  have hG : volumeBiased L t G < ⊤ := by
    convert hg.2 using 1
    rw [volumeBiased_eq_tsum ht, volumeBiased_eq_tsum ht]
    simp only [G, finLift_coe]
    rfl
  have hV : volumeBiased L s (finLift (Auxiliary52.posOp L s t G)) < ⊤ :=
    hmean G hmG ▸ hG
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  obtain ⟨x, hx⟩ := D.2
  let B := shift D (-x)
  have hB0 : (0 : Site) ∈ B.1 := by
    simpa only [add_neg_cancel] using (Z6.Auxiliary77.mem_shift D.1 x (-x)).2 hx
  have hpB : p L s B ≠ 0 := by
    change p L s (shift D (-x)) ≠ 0
    rwa [p_shift]
  have hcB : (B.1.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast B.2.card_pos.ne'
  rw [volumeBiased_eq_tsum hs] at hV
  have hroot := le_tsum (fun C : Finset Site =>
    percolationMeasure L s {ω | cluster ω 0 = (C : Set Site)} *
      (mass (C : Set Site) * finLift (Auxiliary52.posOp L s t G) (C : Set Site))) B.1
  have hterm := (ENNReal.div_le_div_right hroot (susceptibility L s)).trans_lt hV
  rw [rooted_p L s B, ite_eq_left hB0, finLift_coe] at hterm
  have hmB : mass (B.1 : Set Site) ≠ 0 := by
    simpa only [mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using hcB
  have hP : Auxiliary52.posOp L s t G B.1 ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top hmB, ENNReal.mul_top hpB,
      ENNReal.top_div_of_ne_top (susceptibility_lt_top hs).ne] at hterm
    exact lt_irrefl _ hterm
  have hsq : (∫⁻ C, ‖g C‖ₑ ^ 2 ∂Auxiliary52.row L s t D.1) < ⊤ := by
    rw [← row_lintegral L s t B G hmG] at hP
    refine lt_top_iff_ne_top.mpr ?_
    convert hP using 1
    rw [row_atoms L s t ht D, row_atoms L s t ht B, lintegral_sum_measure, lintegral_sum_measure,
      ← (shiftEquiv (-x)).tsum_eq (fun A : Shape =>
        ∫⁻ C, G C ∂(Auxiliary52.row L s t B.1 {(A.1 : Set Site)} • Measure.dirac (A.1 : Set Site)))]
    refine tsum_congr fun A => ?_
    simp only [lintegral_smul_measure, lintegral_dirac, G, finLift_coe]
    change _ = Auxiliary52.row L s t (shift D (-x)).1 {((shift A (-x)).1 : Set Site)} •
      ‖g ((shift A (-x)).1 : Set Site)‖ₑ ^ 2
    rw [row_shift hst ht D hD, ← ofReal_norm, ← ofReal_norm, norm_shift hg.1]
  constructor
  · rw [row_atoms L s t ht D, aestronglyMeasurable_sum_measure_iff]
    exact fun A => aestronglyMeasurable_dirac.smul_measure _
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    _ ≤ ∫⁻ C, 1 + ‖g C‖ₑ ^ 2 ∂Auxiliary52.row L s t D.1 := by
      refine lintegral_mono fun C => ?_
      let v := ‖g C‖ₑ
      change v ≤ 1 + v ^ 2
      rcases le_total v 1 with h | h
      · exact h.trans le_self_add
      · exact (by simpa only [one_mul, pow_two] using mul_le_mul_left h v : v ≤ v ^ 2).trans le_add_self
    _ < ⊤ := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨(row_le L s t ht D).trans_lt (susceptibility_lt_top hs), hsq⟩

private noncomputable def entry (L : ℕ) (s t : ℝ≥0) (f g : Set Site → ℂ) (A D : Shape) : ℂ :=
  (joint L s t A D).toReal • (conj (f (D.1 : Set Site)) * g (A.1 : Set Site))

private theorem entry_shift {L : ℕ} {s t : ℝ≥0} {k : UnitAddTorus (Fin 6)}
    {f g : Set Site → ℂ} (hf : IsCovariant k f) (hg : IsCovariant k g)
    (A D : Shape) (z : Site) :
    entry L s t f g (shift A z) (shift D z) = entry L s t f g A D := by
  rw [entry, entry, joint_shift, conj_mul_shift hf hg]

private theorem eNorm_entry (L : ℕ) (s t : ℝ≥0) (f g : Set Site → ℂ) (A D : Shape) :
    ‖entry L s t f g A D‖ₑ = joint L s t A D *
      (‖f (D.1 : Set Site)‖ₑ * ‖g (A.1 : Set Site)‖ₑ) := by
  rw [entry, eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (joint_finite L s t A D), eNorm_mul, RCLike.eNorm_conj]

private theorem entry_summable {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {a : Shape → Site} (ha : Covariant a) {k : UnitAddTorus (Fin 6)}
    {f g : Set Site → ℂ} (hf : f ∈ clusterHilbert L s k) (hg : g ∈ clusterHilbert L t k) :
    Summable fun p : {A : Shape // normalized a A} × Shape => entry L s t f g p.1.1 p.2 := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  let N := {A : Shape // normalized a A}
  let F := fun D : Shape => ‖f (D.1 : Set Site)‖ₑ ^ 2
  let G := fun A : Shape => ‖g (A.1 : Set Site)‖ₑ ^ 2
  have hgSum : (∑' p : N × Shape, joint L s t p.1.1 p.2 * G p.1.1) < ⊤ := by
    rw [tsum_prod' (f := fun p : N × Shape => joint L s t p.1.1 p.2 * G p.1.1)]
    simp_rw [ENNReal.tsum_mul_right]
    have hrow : ∀ A : N, (∑' D, joint L s t A.1 D) = rawWeight L t a A.1 :=
      fun A => by rw [joint_sum_present L hst, weight_eq ht ha, ite_eq_left A.2]
    simp_rw [hrow]
    exact (tsum_comp_le_tsum_of_injective (f := fun A : N => A.1) Subtype.val_injective
      (fun A : Shape => rawWeight L t a A * G A)).trans_lt (weight_sq ht hg a)
  have hfSum : (∑' p : N × Shape, joint L s t p.1.1 p.2 * F p.2) < ⊤ := by
    let E := pairEquiv ha
    have he (p : N × Shape) : joint L s t (E p).2 (E p).1.1 * F (E p).1.1 =
        joint L s t p.1.1 p.2 * F p.2 := by
      change joint L s t (shift p.1.1 (-a p.2)) (shift p.2 (-a p.2)) * F (shift p.2 (-a p.2)) = _
      rw [joint_shift]
      simp only [F, ← ofReal_norm, norm_shift hf.1]
    let R := fun p : N × Shape => joint L s t p.2 p.1.1 * F p.1.1
    have hR : (∑' p : N × Shape, joint L s t p.1.1 p.2 * F p.2) = ∑' p : N × Shape, R p :=
      (tsum_congr fun p => (he p).symm).trans (E.tsum_eq R)
    rw [hR, tsum_prod' (f := R)]
    unfold R
    simp_rw [ENNReal.tsum_mul_right]
    calc
      _ ≤ ∑' D : N, (susceptibility L s * rawWeight L s a D.1) * F D.1 :=
        tsum_le_tsum fun D => mul_le_mul_left (by
          rw [weight_eq hs ha, ite_eq_left D.2, mul_comm]
          exact joint_sum_earlier_le L hst ht D.1) _
      _ = susceptibility L s * ∑' D : N, rawWeight L s a D.1 * F D.1 := by
        simp only [mul_assoc, ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.mul_lt_top (susceptibility_lt_top hs)
        ((tsum_comp_le_tsum_of_injective (f := fun D : N => D.1) Subtype.val_injective
          (fun D : Shape => rawWeight L s a D * F D)).trans_lt (weight_sq hs hf a))
  let major := fun p : N × Shape => joint L s t p.1.1 p.2 * F p.2 + joint L s t p.1.1 p.2 * G p.1.1
  have hmajor (p : N × Shape) : ‖entry L s t f g p.1.1 p.2‖ₑ ≤ major p := by
    dsimp only [major]
    rw [eNorm_entry, ← mul_add]
    apply mul_le_mul_right
    let v := ‖f (p.2.1 : Set Site)‖ₑ
    let w := ‖g (p.1.1.1 : Set Site)‖ₑ
    change v * w ≤ v ^ 2 + w ^ 2
    rcases le_total v w with h | h
    · exact ((mul_le_mul_left h w).trans_eq (pow_two w).symm).trans le_add_self
    · exact ((mul_le_mul_right h v).trans_eq (pow_two v).symm).trans le_self_add
  have hfin : (∑' p, major p) < ⊤ := by
    dsimp only [major]
    rw [tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hfSum, hgSum⟩
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp ((tsum_le_tsum hmajor).trans_lt hfin).ne).of_norm

private noncomputable abbrev lhs (L : ℕ) (s t : ℝ≥0) (a : Shape → Site) (f g : Set Site → ℂ)
    (A : Shape) : ℂ :=
  ((rawWeight L t a A).toReal : ℂ) *
    conj (∑' D, (coeff L s t A D : ℂ) * f (D.1 : Set Site)) * g (A.1 : Set Site)

private noncomputable abbrev rhs (L : ℕ) (s t : ℝ≥0) (a : Shape → Site) (f g : Set Site → ℂ)
    (D : Shape) : ℂ :=
  ((rawWeight L s a D).toReal : ℂ) * conj (f (D.1 : Set Site)) * Auxiliary52.cOp L s t g D.1

private theorem lhs_entry {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site} (ha : Covariant a)
    (f g : Set Site → ℂ) (A : Shape) (hA : normalized a A) :
    lhs L s t a f g A = ∑' D, entry L s t f g A D := by
  unfold lhs
  rw [RCLike.conj_tsum, ← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro D
  simp only [entry, Complex.real_smul, map_mul, map_div₀, map_natCast, Complex.conj_ofReal, weight_eq ht ha,
    ite_eq_left hA, m, joint, n, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, coeff, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_div]
  have hc : (A.1.card : ℂ) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
  by_cases hp : p L t A = 0
  · have h := j_le L hst A D
    rw [hp] at h
    have hj : j L s t A D = 0 := le_bot_iff.mp h
    simp only [hp, hj, ENNReal.toReal_zero, Complex.ofReal_zero, mul_zero, zero_div, zero_mul]
  · have hcp : ((p L t A).toReal : ℂ) ≠ 0 := by
      exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top _ _⟩
    field_simp

private theorem rhs_entry {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site} (ha : Covariant a)
    (f g : Set Site → ℂ) (D : Shape) (hD : normalized a D)
    (hi : p L s D ≠ 0 → Integrable g (Auxiliary52.row L s t D.1)) :
    rhs L s t a f g D = ∑' A, entry L s t f g A D := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  unfold rhs
  rw [weight_eq hs ha, ite_eq_left hD]
  by_cases hp : p L s D = 0
  · have hm : m L s D = 0 := by rw [m, hp, mul_zero, ENNReal.zero_div]
    simp only [entry, joint_eq_row L hst ht, hm, ENNReal.toReal_zero, Complex.ofReal_zero,
      zero_mul, zero_smul, tsum_zero]
  · have h := hi hp
    rw [Auxiliary52.cOp_row L s t ht D.2]
    rw [row_atoms L s t ht D] at h ⊢
    rw [integral_sum_measure h, ← tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [integral_smul_measure, integral_dirac, entry, joint_eq_row L hst ht, ENNReal.toReal_mul]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring

private theorem adjoint {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hmean : ∀ F : Set Site → ℝ≥0∞, Measurable F →
      volumeBiased L s (finLift (Auxiliary52.posOp L s t F)) = volumeBiased L t F)
    {a : Shape → Site} (ha : Covariant a) {k : UnitAddTorus (Fin 6)}
    {f g : Set Site → ℂ} (hf : f ∈ clusterHilbert L s k) (hg : g ∈ clusterHilbert L t k) :
    (∀ D, 0 < (rawWeight L s a D).toReal →
      Integrable (fun q => (mass (Auxiliary52.later D.1 q)).toReal • g (Auxiliary52.later D.1 q)) (Auxiliary52.seedLaw L s t)) ∧
    Summable (lhs L s t a f g) ∧ Summable (rhs L s t a f g) ∧
      (∑' A, lhs L s t a f g A) = ∑' D, rhs L s t a f g D := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  have hi (D : Shape) : p L s D ≠ 0 →
      Integrable g (Auxiliary52.row L s t D.1) :=
    row_integrable_from_mean hst ht hmean hg D
  refine ⟨?_, ?_⟩
  · intro D hD
    apply Auxiliary52.integrable_seed hst ht D.2
    apply hi
    intro hp
    rw [weight_eq hs ha] at hD
    split_ifs at hD <;> simp [m, hp] at hD
  let N : Set Shape := {A | normalized a A}
  let F := fun p : N × Shape => entry L s t f g p.1.1 p.2
  let G := fun p : N × Shape => entry L s t f g p.2 p.1.1
  -- Switch from the later anchor to the earlier anchor in the absolutely convergent series.
  let E := pairEquiv ha
  have hFG (p : N × Shape) : G (E p) = F p := by
    exact entry_shift hf.1 hg.1 p.1.1 p.2 (-a p.2)
  have hF : Summable F := entry_summable hst ht ha hf hg
  have hG : Summable G := E.summable_iff.mp (hF.congr fun p => (hFG p).symm)
  have hFL (A : N) : lhs L s t a f g A = ∑' D, F (A, D) := lhs_entry hst ht ha f g A.1 A.2
  have hGR (D : N) : rhs L s t a f g D = ∑' A, G (D, A) := rhs_entry hst ht ha f g D.1 D.2 (hi D.1)
  have hL : Function.support (lhs L s t a f g) ⊆ N := by
    apply Function.support_subset_iff'.2
    intro A hA
    have h : ¬ normalized a A := hA
    simp only [lhs, weight_eq ht ha, ite_eq_right h, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
  have hR : Function.support (rhs L s t a f g) ⊆ N := by
    apply Function.support_subset_iff'.2
    intro D hD
    have h : ¬ normalized a D := hD
    simp only [rhs, weight_eq hs ha, ite_eq_right h, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
  have hsumL : Summable fun A : N => lhs L s t a f g A := hF.prod.congr fun A => (hFL A).symm
  have hsumR : Summable fun D : N => rhs L s t a f g D := hG.prod.congr fun D => (hGR D).symm
  refine ⟨((hasSum_subtype_iff_of_support_subset hL).mp hsumL.hasSum).summable,
    ((hasSum_subtype_iff_of_support_subset hR).mp hsumR.hasSum).summable, ?_⟩
  rw [← tsum_subtype_eq_of_support_subset hL, ← tsum_subtype_eq_of_support_subset hR]
  simp_rw [hFL, hGR]
  rw [← hF.tsum_prod, ← hG.tsum_prod]
  exact (tsum_congr fun p => (hFG p).symm).trans (E.tsum_eq G)

end Auxiliary118

/-- The backward coefficients condition the monotone two-intensity coupling on the actual present
cluster. Each earlier subcluster receives its share of present volume. -/
theorem backward_averaging_fourier_adjoint_of_inputs
    (h_future_volume_transport : ∀ (κ : ℝ) (_hκ : κ < 1),
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
    let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
    (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
    (∀ f : Set Site → ℝ≥0∞, Measurable f →
      (∀ A : Finset Site, A.Nonempty →
        Ppos βs βt 0 A = 0 ∧
        (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
        ∀ g : Set Site → ℝ≥0∞, Measurable g →
          Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
      (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
        Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
      volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
    (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
      Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
      (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
        ∫ q, f q.1 ∂rootedLaw L βt) ∧
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
      MemLp (fun q => f q.1) p (rootedLaw L βt) →
      (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
        Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
          (seedLaw βs βt)) ∧
      eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
        Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
    (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
      let X := fourierMark θ
      let J := fun b : ℝ =>
        (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
          Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
          (seedLaw βs b)) ∧
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
        ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
    ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
      (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0}
    (hst : βs ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βs))
    let later (A : Shape) (q : (Bond → Bool) × (Bond → Bool)) :=
      ⋃ a ∈ A.1, cluster (seedConfig A.1 q.1 q.2) a
    let Pc (f : Set Site → ℂ) (A : Shape) :=
      (chiReal L βs / (chiReal L β * A.1.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw
    (∀ A, 0 < ((percolationMeasure L β) {ω | occurs A ω}) →
      Summable (coeff βs β A) ∧ (∑' D, coeff βs β A D) = 1 ∧
      (∀ D, 0 ≤ coeff βs β A D) ∧ ∀ k : UnitAddTorus (Fin 6),
        back βs β (fun D => fourierMark k (D.1 : Set Site)) A = fourierMark k (A.1 : Set Site)) ∧
    ∀ (k : UnitAddTorus (Fin 6)) (f g : Set Site → ℂ), f ∈ clusterHilbert L βs k → g ∈ clusterHilbert L β k →
      let lhs A := (w β A : ℂ) * conj (back βs β (fun D => f (D.1 : Set Site)) A) * g (A.1 : Set Site)
      let rhs A := (w βs A : ℂ) * conj (f (A.1 : Set Site)) * Pc g A
      (∀ A, 0 < w βs A → Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • g (later A q)) seedLaw) ∧
      Summable lhs ∧ Summable rhs ∧ (∑' A, lhs A) = ∑' A, rhs A := by
  obtain ⟨C, _, hC⟩ := h_future_volume_transport 0 (by norm_num)
  have hmean := (hC L hL βs β hst hβ).2.1
  intro Site Shape shift anchor hanchor w law present occurs coeff back seedLaw later Pc
  constructor
  · intro A hA
    exact Auxiliary118.averaging L hst A hA
  · intro k f g hf hg lhs rhs
    exact Auxiliary118.adjoint hst hβ (fun F hF => (hmean F hF).2.2) hanchor hf hg

end Z6
