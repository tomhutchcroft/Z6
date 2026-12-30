module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.BackwardAveragingFourierAdjointAux
import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.DyadicAttachmentRowLargeScaleTraceAux
import Z6.Assembly.ExceptionalMixedKernelHilbertSchmidt
import Z6.Assembly.MixedContactTranslationKernelBound
import Z6.Assembly.BackwardAveragingFourierAdjoint

/-!
# Backward transport of the exceptional mixed kernel, conditional on op:mixed

The operator hypothesis on the frequency is not used.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2340

open Auxiliary77 (Site Shape shift)

private theorem jensen_row {ι : Type} [Countable ι] (c : ι → ℝ) (m : ι → ℂ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∑' i, ENNReal.ofReal (c i) ≤ 1) :
    ‖∑' i, (c i : ℂ) * m i‖ₑ ^ 2 ≤ ∑' i, ENNReal.ofReal (c i) * ‖m i‖ₑ ^ 2 := by
  have h1 : ‖∑' i, (c i : ℂ) * m i‖ₑ ≤ ∑' i, ENNReal.ofReal (c i) * ‖m i‖ₑ := by
    refine eNorm_tsum_le_tsum_eNorm.trans (le_of_eq (tsum_congr fun i => ?_))
    rw [eNorm_mul, ← ofReal_norm (c i : ℂ), Complex.norm_real, Real.norm_of_nonneg (hc0 i)]
  calc _ ≤ (∑' i, ENNReal.ofReal (c i) * ‖m i‖ₑ) ^ 2 := pow_le_pow_left' h1 2
    _ ≤ (∑' i, ENNReal.ofReal (c i)) * ∑' i, ENNReal.ofReal (c i) * ‖m i‖ₑ ^ 2 :=
        Auxiliary358.weighted_sq _ _
    _ ≤ 1 * ∑' i, ENNReal.ofReal (c i) * ‖m i‖ₑ ^ 2 := by gcongr
    _ = _ := one_mul _

private theorem hs_jensen {ι : Type} [Countable ι] (W : ι → ℝ≥0∞) (c : ι → ι → ℝ)
    (m : ι → ι → ℂ) (hc0 : ∀ A E, 0 ≤ c A E) (hc : ∀ A, ∑' E, ENNReal.ofReal (c A E) ≤ 1) :
    ∑' A, ∑' B, W A * W B * ‖∑' E, (c A E : ℂ) * m E B‖ₑ ^ 2 ≤
      ∑' A, ∑' E, W A * ENNReal.ofReal (c A E) * ∑' B, W B * ‖m E B‖ₑ ^ 2 := by
  calc _ ≤ ∑' A, ∑' B, W A * W B * ∑' E, ENNReal.ofReal (c A E) * ‖m E B‖ₑ ^ 2 :=
        tsum_le_tsum fun A => tsum_le_tsum fun B => by
          gcongr
          exact jensen_row _ _ (hc0 A) (hc A)
    _ = _ := by
      refine tsum_congr fun A => ?_
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun E => tsum_congr fun B => ?_
      ring

private noncomputable abbrev cf (L : ℕ) (s t : ℝ≥0) (A D : Shape) : ℝ :=
  D.1.card / (A.1.card : ℝ) * (Auxiliary118.j L s t A D).toReal / (Auxiliary118.p L t A).toReal

private theorem raw_eq {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {a : Shape → Site} (ha : Auxiliary77.covariant a) (A : Shape) :
    Auxiliary77.rawWeight L b a A = if a A = 0 then Auxiliary118.m L b A else 0 := by
  have h1 := Auxiliary831.mass_n hb a A
  rw [Auxiliary831.mass_eq hb ha] at h1
  have hχ0 := Auxiliary118.chi_ne_zero L b
  have hχt := (susceptibility_lt_top hb).ne
  have h2 : Auxiliary77.rawWeight L b a A =
      (if a A = 0 then Auxiliary831.prob L b A else 0) * Auxiliary831.n A ^ 2 / susceptibility L b := by
    rw [h1, ENNReal.mul_div_cancel_right hχ0 hχt]
  rw [h2]
  split_ifs with h
  · have hp : Auxiliary831.prob L b A = percolationMeasure L b {ω | Auxiliary118.occurs A ω} := by
      change percolationMeasure L b (Auxiliary150.atom ∅ A) = _
      congr 1
      ext ω
      exact Auxiliary150.atom_empty_iff
    rw [hp]
    simp only [Auxiliary118.m, Auxiliary118.n, Auxiliary118.p, Auxiliary831.n]
    rw [mul_comm, pow_two]
  · simp

private theorem raw_coeff {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site} (ha : Auxiliary77.covariant a)
    (A E : Shape) :
    Auxiliary77.rawWeight L t a A * ENNReal.ofReal (cf L s t A E) =
      if a A = 0 then Auxiliary118.joint L s t A E else 0 := by
  rw [raw_eq ht ha]
  split_ifs with h
  · by_cases hp : Auxiliary118.p L t A = 0
    · have hj : Auxiliary118.j L s t A E = 0 := le_antisymm ((Auxiliary118.j_le L hst A E).trans_eq hp) bot_le
      simp [cf, hp, hj, Auxiliary118.joint]
    have hpt : Auxiliary118.p L t A ≠ ⊤ := measure_ne_top _ _
    have hpr : (Auxiliary118.p L t A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp, hpt⟩
    have hcf : 0 ≤ cf L s t A E := by unfold cf; positivity
    have hA : (A.1.card : ℝ) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (Auxiliary118.m_finite L t A)
      ENNReal.ofReal_ne_top) (Auxiliary118.joint_finite L s t A E)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcf]
    simp only [Auxiliary118.m, Auxiliary118.joint, Auxiliary118.n, cf, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    field_simp
  · simp

private theorem swap_root {a : Shape → Site} (ha : Auxiliary77.covariant a)
    (g : Shape → Shape → ℝ≥0∞) (hg : ∀ A E z, g (shift A z) (shift E z) = g A E) :
    (∑' A, ∑' E, if a A = 0 then g A E else 0) = ∑' A, ∑' E, if a E = 0 then g A E else 0 := by
  let e := Auxiliary831.changeRoot ha Prod.snd (fun _ _ => rfl)
  rw [← tsum_prod (f := fun A E => if a A = 0 then g A E else 0),
    ← tsum_prod (f := fun A E => if a E = 0 then g A E else 0), ← e.tsum_eq]
  refine tsum_congr fun p => ?_
  have hm : e p = (shift p.1 (-(a p.1 + a p.2)), shift p.2 (-(a p.1 + a p.2))) := rfl
  rw [hm]
  dsimp only
  rw [ha, hg]
  have hz : (a p.1 + -(a p.1 + a p.2) = 0) ↔ a p.2 = 0 := by
    constructor <;> intro h <;> [skip; rw [h]] <;> [skip; abel]
    have : -a p.2 = 0 := by rw [← h]; abel
    exact neg_eq_zero.mp this
  simp only [hz]

private theorem joint_column {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (E : Shape) :
    (∑' A, Auxiliary118.joint L s t A E) = Auxiliary118.m L s E * seedSpatialMoment L s t 0 E.1 := by
  simp_rw [Auxiliary118.joint_eq_row L hst ht]
  rw [ENNReal.tsum_mul_left, ← Auxiliary52.row_total L s t E.2]
  congr 1
  have h := congrArg (fun μ : Measure (Set Site) => μ Set.univ) (Auxiliary118.row_atoms L s t ht E)
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at h
  exact h.symm

private theorem reroot {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site} (ha : Auxiliary77.covariant a)
    (r : Shape → ℝ≥0∞) (hr : ∀ E z, r (shift E z) = r E) :
    (∑' A, ∑' E, Auxiliary77.rawWeight L t a A * ENNReal.ofReal (cf L s t A E) * r E) =
      ∑' E, Auxiliary77.rawWeight L s a E * seedSpatialMoment L s t 0 E.1 * r E := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  simp_rw [raw_coeff hst ht ha, ite_mul, zero_mul]
  rw [swap_root ha (fun A E => Auxiliary118.joint L s t A E * r E)
    (fun A E z => by
      rw [hr]
      exact congrArg (· * r E) (Auxiliary118.joint_shift L s t A E z)), tsum_comm]
  refine tsum_congr fun E => ?_
  rw [raw_eq hs ha]
  split_ifs with h
  · rw [ENNReal.tsum_mul_right, joint_column hst ht]
  · simp

private theorem seed_scalar {F ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) :
    F ≤ 2 + ((F - ϑ) / (1 - ϑ) - 1) ^ 2 := by
  have hne : 1 - ϑ ≠ 0 := (sub_pos.mpr h1).ne'
  have he : F - 1 = (1 - ϑ) * ((F - ϑ) / (1 - ϑ) - 1) := by field_simp; ring
  have hsq : (F - 1) ^ 2 ≤ ((F - ϑ) / (1 - ϑ) - 1) ^ 2 := by
    rw [he, mul_pow]
    have : (1 - ϑ) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) this
  nlinarith [sq_nonneg (F - 3 / 2)]

private theorem kernel_cov (k : UnitAddTorus (Fin 6)) (R : Shape → Shape → ℂ)
    (hR : ∀ A C z, R (shift A z) (shift C z) = R A C) (c : ℝ) (A B : Shape) (z : Site) :
    (∑' y : Site, mFourier y k * R (shift A z) (shift B y)) /
        ((c * (shift A z).1.card * B.1.card : ℝ) : ℂ) =
      mFourier z k * ((∑' y : Site, mFourier y k * R A (shift B y)) /
        ((c * A.1.card * B.1.card : ℝ) : ℂ)) := by
  have hc : (shift A z).1.card = A.1.card := Finset.card_map _
  rw [hc, ← mul_div_assoc, ← (Equiv.addRight z).tsum_eq, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, ← Auxiliary77.shift_shift, hR, mFourier_add]
  ring

private theorem rate_sq_le (a : ℝ) : a ^ 2 ≤ 2 + 2 * (a - 1) ^ 2 := by
  nlinarith [sq_nonneg (a - 2)]

private theorem final_scalar {Cm Cu h G d : ℝ} (hCu : 0 < Cu) (hh : 0 ≤ h)
    (hG : 0 < G) (hd : 0 ≤ d) :
    2 * (Cm * Real.exp (4 * h) * G * d) + 4 * G ^ 2 * (Cu * (1 + h) ^ 2 * d / G) ≤
      (2 * Cm + 4 * Cu) * Real.exp (4 * h) * G * d := by
  have h1 : (1 + h) ^ 2 ≤ Real.exp (4 * h) := by
    have ha : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have hb : (1 + h) ^ 2 ≤ Real.exp h ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    rw [← Real.exp_nat_mul] at hb
    exact hb.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
  have he : 4 * G ^ 2 * (Cu * (1 + h) ^ 2 * d / G) = 4 * Cu * (1 + h) ^ 2 * G * d := by
    field_simp
  rw [he]
  have : 4 * Cu * (1 + h) ^ 2 * G * d ≤ 4 * Cu * Real.exp (4 * h) * G * d := by gcongr
  nlinarith

private theorem rate_identity {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β) (A : Shape) :
    (attachMoment L β A.1 1).toReal / (chiReal L β * A.1.card) =
      flowG L β * attachRate L β 1 A.1 := by
  rw [attachRate, volumeMoment_one, ← chiReal_coe, show flowG L β * A.1.card * chiReal L β =
    flowG L β * (chiReal L β * A.1.card) by ac_rfl, ← mul_div_assoc,
    mul_div_mul_left _ _ hG.ne']

private theorem cf_zero {L : ℕ} {s t : ℝ≥0} {A : Shape} (hp : Auxiliary118.p L t A = 0) (E : Shape) :
    cf L s t A E = 0 := by
  simp [cf, hp]

private theorem cf_nonneg {L : ℕ} {s t : ℝ≥0} (A E : Shape) : 0 ≤ cf L s t A E := by
  unfold cf
  positivity

end Auxiliary2340

set_option linter.unusedVariables false in
/-- Conditional on `mixed_attachment_kernel_decomposition`, used for the domination `‖K^-‖ ≤ Re
K^-(0)`, the frequency-zero plus/minus split and the untransported Hilbert-Schmidt square of
`K^-`. -/
theorem backward_transport_exceptional_kernel_of_inputs
    (h_mixed_attachment_kernel_decomposition : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Site := Fin 6 → ℤ
        let Shape := {A : Finset Site // A.Nonempty}
        let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
        let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
          mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
        let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
          ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
        ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
        let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
          if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
        let ϑ := Real.exp (-h)
        let D (A : Shape) := attachRate L βs 1 A.1
        let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
        let q := 1 + ϑ / 4
        let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
        let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
          let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
          let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
            p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
          ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
        let plusContact (A C : Shape) :=
          if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
            ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
          else 0
        let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
          (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
            ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
        let minus k (A B : Shape) := mixed β k A B - plus k A B
        let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
        let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
          ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
            ENNReal.ofReal (nrm s f * nrm t g)
        let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
          ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
        let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
        (∀ k, (∀ A B, mixed β k A B = plus k A B + minus k A B ∧
                 ‖plus k A B‖ ≤ (plus 0 A B).re ∧ ‖minus k A B‖ ≤ (minus 0 A B).re) ∧
           op βs β (plus k) ≤ ENNReal.ofReal (C * flowG L β ^ 2) ∧
           (∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
              ENNReal.ofReal ((C * flowG L β ^ (3 / 2 : ℝ)) ^ 2)) ∧
           hsSq βs β (minus k) ≤ ENNReal.ofReal (C * Real.exp (4 * h) * flowG L β * d)) ∧
        let G := flowG L β
        S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
        max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
          C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
            d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let ϑ := Real.exp (-h)
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    ∀ k, ((∃ c > (0 : ℝ), ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) ∨
      (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16)) →
    hsSq β β (fun A B => back βs β (fun E => mixed β k E B - plus k E B) A) ≤
      ENNReal.ofReal (C * Real.exp (4 * h) * G * d) := by
  obtain ⟨Cm, hCm, Lm, Hm⟩ := h_mixed_attachment_kernel_decomposition δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cu, hCu, Lu, Hu⟩ := exceptional_mixed_kernel_hilbert_schmidt δ M c₀ K K' hc₀ hc₀₁
  refine ⟨2 * Cm + 4 * Cu, by positivity, max (max Lm Lu) (max 1 ⌈c₀⁻¹ / 1⌉₊), ?_⟩
  intro L hL T H βs β hst hβ hentry hT h d hlen _Site _Shape sh term mixed anchor hanchor w
    Mark size op B perp left both law present occurs coeff back ϑ G D U q law' good plusContact
    plus hsSq k _hk
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLm, hLu⟩, hL1, hLε⟩ := hL
  obtain ⟨hk0, -⟩ := Hm L hLm T H βs β hst hβ hentry hT hlen anchor hanchor
  obtain ⟨hdecK, -, -, hhsK⟩ := hk0 k
  obtain ⟨hdec0, -, -, -⟩ := hk0 0
  obtain ⟨-, -, hUsq, -⟩ := Hu L hLu T H βs β hst hβ hentry hT hlen anchor hanchor
  clear Hm Hu h_mixed_attachment_kernel_decomposition hk0
  obtain ⟨hav, -⟩ := backward_averaging_fourier_adjoint hL1 hst.le hβ anchor hanchor
  have hkb := (mixed_contact_translation_kernel_bound hL1 hst hβ 0).1
  -- scalar facts on the window
  have hs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  have hcov : Auxiliary77.covariant anchor := hanchor
  obtain ⟨hd, hd1⟩ := Auxiliary154.small_coupling hL1 H one_pos hLε hβ hentry hT
  have hS0 := Auxiliary269.one_le_entryS0 hL1
  have hh : 0 < h := sub_pos.mpr (Auxiliary154.clock_lt hL1 hst hβ (by linarith))
  have hϑ : 0 < ϑ := Real.exp_pos _
  have hϑ₁ : ϑ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hG : 0 < G := Auxiliary49.flowG_pos_of_mean_one hβ (Auxiliary154.attach_mean hL1 hβ)
  have hw (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Auxiliary77.Shape) :
      ENNReal.ofReal (w b A) = Auxiliary77.rawWeight L b anchor A :=
    ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hb anchor A)
  -- the kernel `K^-` and its pointwise bound by the right-hand rate
  obtain ⟨m, hm⟩ : ∃ m : Auxiliary77.Shape → Auxiliary77.Shape → ℂ,
      m = fun E B => mixed β k E B - plus k E B := ⟨_, rfl⟩
  have hright (A : Auxiliary77.Shape) : (attachMoment L β A.1 1).toReal / (chiReal L β * A.1.card) =
      G * attachRate L β 1 A.1 := Auxiliary2340.rate_identity hG A
  have hmb (E B : Auxiliary77.Shape) : ‖m E B‖ ≤ G * attachRate L β 1 B.1 := by
    have h1 : ‖mixed β k E B - plus k E B‖ ≤ (mixed β 0 E B - plus 0 E B).re := (hdecK E B).2.2
    have h2 : ‖plus 0 E B‖ ≤ (plus 0 E B).re := (hdec0 E B).2.1
    have h3 : (mixed β 0 E B).re ≤ min ((attachMoment L β E.1 1).toReal / (chiReal L β * E.1.card))
        ((attachMoment L β B.1 1).toReal / (chiReal L β * B.1.card)) := (hkb E B).2.2
    rw [hm]
    rw [Complex.sub_re] at h1
    rw [← hright B]
    linarith [norm_nonneg (plus 0 E B), min_le_right
      ((attachMoment L β E.1 1).toReal / (chiReal L β * E.1.card))
      ((attachMoment L β B.1 1).toReal / (chiReal L β * B.1.card))]
  -- translation covariance of `K^-` in the left shape
  have hUs (A : Auxiliary77.Shape) (z : Auxiliary77.Site) : U (Auxiliary77.shift A z) = U A := by
    show ((seedSpatialMoment L βs β 0 (A.1.map (Equiv.addRight z).toEmbedding)).toReal - ϑ) /
      (1 - ϑ) = ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    rw [Auxiliary60.moment_shift]
  have hPC (A C : Auxiliary77.Shape) (z : Auxiliary77.Site) :
      ((plusContact (Auxiliary77.shift A z) (Auxiliary77.shift C z) : ℝ) : ℂ) = plusContact A C :=
    congrArg (fun x : ℝ => (x : ℂ)) (Auxiliary831.plus_shift L βs β q (fun E => U E ≤ 2)
      (fun A z => by rw [hUs]) A C z)
  have hmcov (E B : Auxiliary77.Shape) (z : Auxiliary77.Site) :
      m (Auxiliary77.shift E z) B = mFourier z k * m E B := by
    have hx := Auxiliary120.mixed_covariant hG k E B z 0
    rw [Auxiliary77.shift_zero, sub_zero] at hx
    have hp : plus k (Auxiliary77.shift E z) B = mFourier z k * plus k E B :=
      Auxiliary2340.kernel_cov k (fun A C => ((plusContact A C : ℝ) : ℂ)) hPC (chiReal L β) E B z
    have hx' : mixed β k (Auxiliary77.shift E z) B = mFourier z k * mixed β k E B := hx
    rw [hm]
    simp only
    rw [hx', hp]
    ring
  let Wt := Auxiliary77.rawWeight L β anchor
  let Ws := Auxiliary77.rawWeight L βs anchor
  have hrinv (E : Auxiliary77.Shape) (z : Auxiliary77.Site) :
      (∑' B, Wt B * ‖m (Auxiliary77.shift E z) B‖ₑ ^ 2) = ∑' B, Wt B * ‖m E B‖ₑ ^ 2 := by
    refine tsum_congr fun B => ?_
    rw [hmcov, ← ofReal_norm, ← ofReal_norm, norm_mul, Auxiliary77.phase_norm, one_mul]
  -- the row bound `r(E) ≤ 4 G²`
  have hvar : (∑' B, Wt B * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2)) ≤
      ENNReal.ofReal d := by
    rw [Auxiliary154.shape_average hβ anchor (fun A => ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))
      (fun A z => by rw [Auxiliary154.attachRate_shift]), Auxiliary154.rate_variance hL1 hβ]
    exact Auxiliary154.eta_le H hβ (by linarith) hT
  have hrow (E : Auxiliary77.Shape) : (∑' B, Wt B * ‖m E B‖ₑ ^ 2) ≤ ENNReal.ofReal (4 * G ^ 2) := by
    have hpt (B : Auxiliary77.Shape) : Wt B * ‖m E B‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * G ^ 2) * Wt B +
        ENNReal.ofReal (2 * G ^ 2) * (Wt B * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2)) := by
      have hn : ‖m E B‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * G ^ 2) +
          ENNReal.ofReal (2 * G ^ 2) * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hmb E B
        have h2 := Auxiliary2340.rate_sq_le (attachRate L β 1 B.1)
        have h3 : ‖m E B‖ ^ 2 ≤ (G * attachRate L β 1 B.1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg G]
      calc Wt B * ‖m E B‖ₑ ^ 2 ≤ Wt B * (ENNReal.ofReal (2 * G ^ 2) +
            ENNReal.ofReal (2 * G ^ 2) * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2)) := by
            gcongr
        _ = _ := by ring
    calc (∑' B, Wt B * ‖m E B‖ₑ ^ 2) ≤ ∑' B, (ENNReal.ofReal (2 * G ^ 2) * Wt B +
          ENNReal.ofReal (2 * G ^ 2) * (Wt B * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2))) :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal (2 * G ^ 2) * (∑' B, Wt B) + ENNReal.ofReal (2 * G ^ 2) *
          ∑' B, Wt B * ENNReal.ofReal ((attachRate L β 1 B.1 - 1) ^ 2) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 * G ^ 2) * 1 + ENNReal.ofReal (2 * G ^ 2) * ENNReal.ofReal d := by
          rw [Auxiliary77.rawWeight_total hβ anchor]
          gcongr
      _ ≤ ENNReal.ofReal (4 * G ^ 2) := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg G]
  -- the backward coefficients form a sub-probability row
  have hc0 (A E : Auxiliary77.Shape) : 0 ≤ Auxiliary2340.cf L βs β A E := Auxiliary2340.cf_nonneg A E
  have hc1 (A : Auxiliary77.Shape) : (∑' E, ENNReal.ofReal (Auxiliary2340.cf L βs β A E)) ≤ 1 := by
    by_cases hp : Auxiliary118.p L β A = 0
    · simp only [Auxiliary2340.cf_zero hp, ENNReal.ofReal_zero, tsum_zero]
      exact zero_le_one
    have hav' := hav A (pos_iff_ne_zero.mpr hp)
    have hsum : Summable (Auxiliary2340.cf L βs β A) := hav'.1
    have h1 : (∑' E, Auxiliary2340.cf L βs β A E) = 1 := hav'.2.1
    rw [← ENNReal.ofReal_tsum_of_nonneg (hc0 A) hsum, h1, ENNReal.ofReal_one]
  -- the seed moment density
  have hseed (E : Auxiliary77.Shape) :
      seedSpatialMoment L βs β 0 E.1 ≤ 2 + ENNReal.ofReal ((U E - 1) ^ 2) := by
    have hfin : seedSpatialMoment L βs β 0 E.1 ≠ ⊤ := by
      rw [← Auxiliary52.row_total L βs β E.2]
      exact Auxiliary52.row_finite hs hβ E.2
    rw [← ENNReal.ofReal_toReal hfin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Auxiliary2340.seed_scalar hϑ hϑ₁)
  -- the two sums of the final estimate
  have hhs : (∑' E, Ws E * ∑' B, Wt B * ‖m E B‖ₑ ^ 2) ≤
      ENNReal.ofReal (Cm * Real.exp (4 * h) * G * d) := by
    have hx : hsSq βs β (fun E B => mixed β k E B - plus k E B) ≤
        ENNReal.ofReal (Cm * Real.exp (4 * h) * G * d) := hhsK
    refine le_of_eq_of_le ?_ hx
    rw [hm]
    show _ = ∑' A, ∑' B, ENNReal.ofReal (w βs A * w β B) * ‖mixed β k A B - plus k A B‖ₑ ^ 2
    refine tsum_congr fun A => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun B => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hw βs hs A, hw β hβ B, mul_assoc]
  have hU : (∑' E, Ws E * ENNReal.ofReal ((U E - 1) ^ 2)) ≤
      ENNReal.ofReal (Cu * (1 + h) ^ 2 * d / G) := by
    have hx : (∑' A, ENNReal.ofReal (w βs A * (U A - 1) ^ 2)) ≤
        ENNReal.ofReal (Cu * (1 + h) ^ 2 * d / G) := hUsq
    refine le_of_eq_of_le (tsum_congr fun E => ?_) hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hw βs hs E]
  -- assemble: Jensen, rerooting, the density bound and the two sums
  calc hsSq β β (fun A B => back βs β (fun E => mixed β k E B - plus k E B) A)
      = ∑' A, ∑' B, Wt A * Wt B * ‖∑' E, (Auxiliary2340.cf L βs β A E : ℂ) * m E B‖ₑ ^ 2 := by
        rw [hm]
        show ∑' A, ∑' B, ENNReal.ofReal (w β A * w β B) *
          ‖back βs β (fun E => mixed β k E B - plus k E B) A‖ₑ ^ 2 = _
        refine tsum_congr fun A => tsum_congr fun B => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hw β hβ A, hw β hβ B]
    _ ≤ ∑' A, ∑' E, Wt A * ENNReal.ofReal (Auxiliary2340.cf L βs β A E) *
          ∑' B, Wt B * ‖m E B‖ₑ ^ 2 :=
        Auxiliary2340.hs_jensen Wt (Auxiliary2340.cf L βs β) m hc0 hc1
    _ = ∑' E, Ws E * seedSpatialMoment L βs β 0 E.1 * ∑' B, Wt B * ‖m E B‖ₑ ^ 2 :=
        Auxiliary2340.reroot hst.le hβ hcov (fun E => ∑' B, Wt B * ‖m E B‖ₑ ^ 2) hrinv
    _ ≤ ∑' E, (2 * (Ws E * ∑' B, Wt B * ‖m E B‖ₑ ^ 2) +
          ENNReal.ofReal (4 * G ^ 2) * (Ws E * ENNReal.ofReal ((U E - 1) ^ 2))) := by
        refine tsum_le_tsum fun E => ?_
        calc Ws E * seedSpatialMoment L βs β 0 E.1 * ∑' B, Wt B * ‖m E B‖ₑ ^ 2
            ≤ Ws E * (2 + ENNReal.ofReal ((U E - 1) ^ 2)) * ∑' B, Wt B * ‖m E B‖ₑ ^ 2 := by
              gcongr
              exact hseed E
          _ = 2 * (Ws E * ∑' B, Wt B * ‖m E B‖ₑ ^ 2) +
              (Ws E * ENNReal.ofReal ((U E - 1) ^ 2)) * ∑' B, Wt B * ‖m E B‖ₑ ^ 2 := by ring
          _ ≤ 2 * (Ws E * ∑' B, Wt B * ‖m E B‖ₑ ^ 2) +
              (Ws E * ENNReal.ofReal ((U E - 1) ^ 2)) * ENNReal.ofReal (4 * G ^ 2) := by
              gcongr
              exact hrow E
          _ = _ := by ring
    _ = 2 * (∑' E, Ws E * ∑' B, Wt B * ‖m E B‖ₑ ^ 2) +
          ENNReal.ofReal (4 * G ^ 2) * ∑' E, Ws E * ENNReal.ofReal ((U E - 1) ^ 2) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 * ENNReal.ofReal (Cm * Real.exp (4 * h) * G * d) +
          ENNReal.ofReal (4 * G ^ 2) * ENNReal.ofReal (Cu * (1 + h) ^ 2 * d / G) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 * Cm + 4 * Cu) * Real.exp (4 * h) * G * d) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (Auxiliary2340.final_scalar hCu hh.le hG hd.le)

end Z6
