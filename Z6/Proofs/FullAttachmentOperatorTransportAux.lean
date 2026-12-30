module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Evolution.AlternatingClusterKernel
public import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedMixedEndPairForcingBound

/-! # Estimates for full attachment operator transport -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary121

open Auxiliary77 (Site Shape shift rep covariant weight rawWeight markUnit sqIntegrable operate pairing)

noncomputable def anchor (A : Shape) : Site :=
  fun i => (A.1.image (fun x => x i)).min' (A.2.image _)

theorem anchor_covariant : covariant anchor := by
  classical
  intro A z
  funext i
  have he : ((shift A z).1.image (fun x => x i)) =
      (A.1.image (fun x => x i)).image (fun n => n + z i) := by
    simp only [shift, Finset.map_eq_image, Finset.image_image, Equiv.toEmbedding_apply,
      Equiv.coe_addRight, Pi.add_apply, Function.comp_def]
  simp only [anchor, Pi.add_apply]
  let S := A.1.image (fun x => x i)
  have hS : S.Nonempty := A.2.image _
  calc
    _ = (S.image (fun n => n + z i)).min' (hS.image _) := by congr 1
    _ = _ := Finset.min'_image (f := fun n : ℤ => n + z i)
      (fun _ _ h => add_le_add_left h _) S (hS.image _)

private theorem coe_shift (A : Shape) (z : Site) :
    ((shift A z).1 : Set Site) = (· + z) '' (A.1 : Set Site) := by
  classical
  simp [shift, Finset.map_eq_image]

theorem eval_shift {f : Set Site → ℂ} {k : UnitAddTorus (Fin 6)}
    (hf : IsCovariant k f) (A : Shape) (z : Site) :
    f (shift A z).1 = mFourier z k * f A.1 := by
  rw [coe_shift, ← show z +ᵥ (A.1 : Set Site) = (· + z) '' (A.1 : Set Site) from by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    simp only [add_comm z]]
  exact hf _ A.1.finite_toSet z

private theorem volumeBiased_shape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (F : Set Site → ℝ≥0∞) (hF : ∀ A, F (rep a A).1 = F A.1) :
    (∑' A, ENNReal.ofReal (weight L β a A) * F A.1) = volumeBiased L β F := by
  classical
  simp only [weight, ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hβ a _), Auxiliary77.rawWeight_test hβ]
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
  congr 1
  apply tsum_congr
  intro A
  by_cases hA : A.Nonempty
  · simp only [finLift_coe, dite_eq_left hA, hF]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

private noncomputable def rootShape (a : Shape → Site) (ω : Bond → Bool) : Shape :=
  (Auxiliary45.finiteCluster 0 ω).elim ⟨{0}, by simp⟩
    (fun C => if h : C.Nonempty then rep a ⟨C, h⟩ else ⟨{0}, by simp⟩)

private instance shapeMeasurable : MeasurableSpace Shape := ⊤
private instance : MeasurableSingletonClass Shape := ⟨fun _ => trivial⟩

private theorem measurable_rootShape (a : Shape → Site) : Measurable (rootShape a) := by
  let r : Option (Finset Site) → Shape := fun C =>
    C.elim ⟨{0}, by simp⟩ (fun D => if h : D.Nonempty then rep a ⟨D, h⟩ else ⟨{0}, by simp⟩)
  exact (measurable_of_countable r).comp (Auxiliary45.measurable_finiteCluster 0)

private noncomputable def biasedConfig (L : ℕ) (β : ℝ≥0) : Measure (Bond → Bool) :=
  (percolationMeasure L β).withDensity
    (fun ω => ((cluster ω 0).encard : ℝ≥0∞) / susceptibility L β)

private theorem lintegral_biasedConfig (L : ℕ) (β : ℝ≥0) {g : (Bond → Bool) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂biasedConfig L β = (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * g ω
      ∂percolationMeasure L β) / susceptibility L β := by
  rw [biasedConfig, lintegral_withDensity_eq_lintegral_mul _
    (measurable_encard_cluster.div_const _) hg]
  simp only [Pi.mul_apply, div_eq_mul_inv]
  simp_rw [mul_right_comm _ (susceptibility L β)⁻¹]
  exact lintegral_mul_const _ (measurable_encard_cluster.mul hg)

private theorem ae_rootShape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Shape, (A.1 : Set Site) = cluster ω 0 ∧
      rootShape a ω = rep a A := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hw
  have hA : (hw 0).toFinset.Nonempty := ⟨0, (hw 0).mem_toFinset.mpr (mem_cluster_self _ _)⟩
  exact ⟨⟨_, hA⟩, (hw 0).coe_toFinset, by simp [rootShape, Auxiliary45.finiteCluster, hw 0, hA]⟩

private theorem shape_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (A : Shape) :
    ((biasedConfig L β).map (rootShape a)) {A} = rawWeight L β a A := by
  classical
  let F (C : Shape) : ℝ≥0∞ := if C = A then 1 else 0
  have heval : (∫⁻ C, F C ∂(biasedConfig L β).map (rootShape a)) =
      ((biasedConfig L β).map (rootShape a)) {A} := by
    simpa [F, Set.indicator_apply, eq_comm] using
      (lintegral_indicator_one (μ := (biasedConfig L β).map (rootShape a)) (measurableSet_singleton A))
  rw [← heval, lintegral_map (measurable_of_countable _) (measurable_rootShape a),
    lintegral_biasedConfig L β (g := fun ω => F (rootShape a ω))
      ((measurable_of_countable F).comp (measurable_rootShape a)), rawWeight, volumeBiased]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_rootShape hβ a] with ω ⟨C, hC, hrep⟩
  rw [hrep, ← hC, finLift_coe, dite_eq_left C.2]

private theorem shape_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (F : Set Site → ℂ) (hF : ∀ A, F (rep a A).1 = F A.1)
    (habs : Summable fun A => weight L β a A * ‖F A.1‖) :
    volumeBiasedComplex L β (fun _ C => F C) =
      ∑' A, (weight L β a A : ℂ) * F A.1 := by
  let ν := (biasedConfig L β).map (rootShape a)
  let f := fun A : Shape => F A.1
  have hi : Integrable f ν := by
    refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    have he : (∑' A : Shape, ‖f A‖ₑ * ν {A}) = ENNReal.ofReal (∑' A, weight L β a A * ‖F A.1‖) := by
      have hn (A : Shape) : 0 ≤ weight L β a A * ‖F A.1‖ :=
        mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      rw [ENNReal.ofReal_tsum_of_nonneg hn habs]
      apply tsum_congr
      intro A
      rw [show ν {A} = rawWeight L β a A from shape_mass hβ a A,
        ENNReal.ofReal_mul (show 0 ≤ weight L β a A from ENNReal.toReal_nonneg), weight,
        ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hβ a A), ofReal_norm, mul_comm]
    rw [he]
    exact ENNReal.ofReal_lt_top
  have hs : (∫ A, f A ∂ν) = ∑' A, (weight L β a A : ℂ) * F A.1 := by
    rw [integral_countable hi]
    simp only [measureReal_def, ν, shape_mass hβ a, weight, f, Complex.real_smul]
  rw [← hs]
  dsimp only [ν]
  rw [integral_map (measurable_rootShape a).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, biasedConfig,
    integral_withDensity_eq_integral_toReal_smul (measurable_encard_cluster.div_const _)]
  · unfold volumeBiasedComplex
    rw [div_eq_mul_inv, ← integral_mul_const, chiReal_coe]
    apply integral_congr_ae
    filter_upwards [ae_rootShape hβ a] with ω ⟨C, hC, hrep⟩
    simp only [f, hrep, hF, hC, ENNReal.toReal_div, Complex.real_smul, Complex.ofReal_div]
    ring
  · exact (ae_encard_cluster_ne_top hβ).mono fun ω hω =>
      ENNReal.div_lt_top hω (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β)))

theorem square_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (f : Set Site → ℂ) (hf : ∀ A, ‖f (rep a A).1‖ = ‖f A.1‖) :
    (∑' A, ENNReal.ofReal (weight L β a A) * ‖f A.1‖ₑ ^ 2) =
      volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  refine volumeBiased_shape hβ (fun A => ‖f A‖ₑ ^ 2) ?_
  intro A
  simp only [← ofReal_norm, hf]

theorem weighted_square_eq {ι : Type*} {w : ι → ℝ} {f : ι → ℂ}
    (hw : ∀ A, 0 ≤ w A) (hf : (∑' A, ENNReal.ofReal (w A) * ‖f A‖ₑ ^ 2) ≠ ⊤) :
    sqIntegrable w f ∧ ENNReal.ofReal (∑' A, w A * ‖f A‖ ^ 2) =
      ∑' A, ENNReal.ofReal (w A) * ‖f A‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hw _)] at hf ⊢
  have hs : Summable (fun A => w A * ‖f A‖ ^ 2) := by
    apply (ENNReal.summable_toReal hf).congr
    intro A
    exact ENNReal.toReal_ofReal (mul_nonneg (hw _) (sq_nonneg _))
  exact ⟨hs, ENNReal.ofReal_tsum_of_nonneg (fun A => mul_nonneg (hw A) (sq_nonneg _)) hs⟩

noncomputable def mixed (L : ℕ) (β : ℝ≥0) (k : UnitAddTorus (Fin 6))
    (A C : Shape) : ℂ :=
  (∑' z : Site, mFourier z k * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift C z).1) /
    ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)

private theorem contact_eq (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    markedContactKernel L β (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L β A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one, Auxiliary77.contact]
  let f (x y : Site) := ENNReal.ofReal (attachWeight L A.1 x) *
    twoPointOff L β (A.1 ∪ C.1) x y * ENNReal.ofReal (attachWeight L C.1 y)
  have hf (x y : Site) : f x y ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top
  have hrow (x : Site) : (∑' y, f x y) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L C.1)]
    · exact ENNReal.sum_ne_top.mpr fun y _ => hf x y
    · intro y hy
      simp [f, Auxiliary77.attachWeight_zero_of_notMem L C.1 y hy]
  change ((∑' x, ∑' y, f x y).toReal : ℂ) = _
  rw [ENNReal.tsum_toReal_eq hrow]
  congr 1
  apply tsum_congr
  intro x
  rw [ENNReal.tsum_toReal_eq (hf x)]
  exact tsum_congr fun y => by
    simp [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]

private theorem mixed_eq_kernel {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    mixed L β k A C = (flowG L β ^ 2 : ℂ) * Auxiliary77.kernel L β k A C := by
  rw [mixed, Auxiliary77.kernel]
  simp_rw [contact_eq]
  let D : ℝ := chiReal L β * A.1.card * C.1.card
  let Q : ℂ := ∑' z : Site, mFourier z k * (Auxiliary77.contact L β A (shift C z) : ℂ)
  change Q / (D : ℂ) = (flowG L β : ℂ)^2 *
    (((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ * Q)
  rw [show flowG L β ^ 2 * chiReal L β * (A.1.card : ℝ) * C.1.card =
    flowG L β ^ 2 * D by dsimp [D]; ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_inv_rev, div_eq_mul_inv]
  have hz : (flowG L β ^ 2 : ℂ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hG.ne')
  calc
    _ = ((flowG L β ^ 2 : ℂ) * (flowG L β ^ 2 : ℂ)⁻¹) * (Q * (D : ℂ)⁻¹) := by
      rw [mul_inv_cancel₀ hz, one_mul]
    _ = _ := by ring

private theorem mixed_translate {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) (x y : Site) :
    mixed L β k (shift A x) (shift C y) = mFourier (x - y) k * mixed L β k A C := by
  rw [mixed_eq_kernel hG, Auxiliary77.kernel_translate, mixed_eq_kernel hG]
  ring

theorem mixed_le_one {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) : ‖mixed L β k A C‖ ≤ 1 := by
  have hχ := chiReal_pos (L := L) (by simpa using hβ : ENNReal.ofReal (β : ℝ) < _)
  rw [mixed_eq_kernel hG, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hG.le]
  refine (mul_le_mul_of_nonneg_left (Auxiliary77.kernel_bound hL hβ k A C) (sq_nonneg _)).trans_eq ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hχ.le))]
  field_simp

theorem mixed_action {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {k : UnitAddTorus (Fin 6)} {f : Set Site → ℂ} (hf : IsCovariant k f)
    (hs : sqIntegrable (weight L β anchor) (fun C => f C.1))
    (he : ∀ A : Shape, volumeBiasedComplex L β (fun _ C =>
      finLift (fun B => if h : B.Nonempty then mixed L β k A ⟨B,h⟩ * f B else 0) C) =
      (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1)
    (A : Shape) :
    operate (weight L β anchor) (mixed L β k) (fun C => f C.1) A =
      (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1 := by
  classical
  rw [← he A]
  symm
  let F := finLift (fun B => if h : B.Nonempty then mixed L β k A ⟨B,h⟩ * f B else 0)
  have hF (C : Shape) : F C.1 = mixed L β k A C * f C.1 := by simp [F, finLift_coe, C.2]
  have hshift (C : Shape) (z : Site) : F (shift C z).1 = F C.1 := by
    have ht : mixed L β k A (shift C z) = mFourier (-z) k * mixed L β k A C := by
      simpa only [Auxiliary77.shift_zero, zero_sub] using mixed_translate hG k A C 0 z
    rw [hF, hF, ht, eval_shift hf, mul_mul_mul_comm, ← mFourier_add, neg_add_cancel]
    simp [mFourier_zero]
  have habs := Auxiliary77.l1_of_l2 (w := weight L β anchor) (fun _ => ENNReal.toReal_nonneg)
    (Auxiliary77.weight_hasSum hβ anchor) hs
  have hbound (C : Shape) : weight L β anchor C * ‖F C.1‖ ≤
      weight L β anchor C * ‖f C.1‖ := by
    rw [hF, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (mixed_le_one hL hβ hG k A C)) ENNReal.toReal_nonneg
  rw [show (fun (_ : Bond → Bool) C => finLift (fun B => if h : B.Nonempty then
    mixed L β k A ⟨B,h⟩ * f B else 0) C) = (fun _ C => F C) by rfl]
  rw [shape_integral hβ F (fun C => hshift C (-anchor C))
    (habs.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hbound)]
  exact tsum_congr fun C => by rw [hF, mul_assoc]

theorem op_norm_invariant {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    {k : UnitAddTorus (Fin 6)} {f : Set Site → ℂ}
    (he : ∀ A : Shape, operate (weight L β anchor) (mixed L β k) (fun C => f C.1) A =
      (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1)
    (A : Shape) (z : Site) :
    ‖markedBlock L β (fun _ _ _ _ => 1) f (shift A z).1‖ =
      ‖markedBlock L β (fun _ _ _ _ => 1) f A.1‖ := by
  have h : operate (weight L β anchor) (mixed L β k) (fun C => f C.1) (shift A z) =
      mFourier z k * operate (weight L β anchor) (mixed L β k) (fun C => f C.1) A := by
    rw [operate, operate, ← tsum_mul_left]
    refine tsum_congr fun C => ?_
    have ht : mixed L β k (shift A z) C = mFourier z k * mixed L β k A C := by
      simpa only [Auxiliary77.shift_zero, sub_zero] using mixed_translate hG k A C z 0
    rw [ht]
    ring
  rw [he, he] at h
  have hh := congrArg norm h
  simp only [norm_mul, Auxiliary77.phase_norm, one_mul] at hh
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hG.ne')))) hh

theorem contact_bound {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (event : Shape → Shape → Site → Site → Set ((Bond → Bool) × (Bond → Bool)))
    (hEvent : ∀ A C u v p, p ∈ event A C u v →
      v ∈ cluster (fun e => p.1 e || p.2 e) u)
    (test : Shape → Shape → Prop) [DecidableRel test]
    (A C : Shape) (z : Site) :
    (if test A (shift C z) then ∑' u : Site, ∑' v : Site,
      attachWeight L A.1 u *
        (((percolationMeasure L s).prod (percolationMeasure L (t - s))) (event A (shift C z) u v)).toReal *
        attachWeight L (shift C z).1 v else 0) ≤ Auxiliary77.majorant L t A C z := by
  classical
  have hp (u v : Site) :
      ((percolationMeasure L s).prod (percolationMeasure L (t - s)) (event A (shift C z) u v)).toReal ≤
        (twoPoint L t (v - u)).toReal := by
    have hm : Measurable (fun p : (Bond → Bool) × (Bond → Bool) => fun e => p.1 e || p.2 e) :=
      measurable_pi_iff.mpr fun e => by
        have hf : Measurable (fun p : Bool × Bool => p.1 || p.2) :=
          measurable_of_countable _
        have hpair : Measurable (fun p : (Bond → Bool) × (Bond → Bool) => (p.1 e, p.2 e)) :=
          ((measurable_pi_apply e).comp measurable_fst).prodMk
            ((measurable_pi_apply e).comp measurable_snd)
        exact hf.comp hpair
    have hE : MeasurableSet {ω : Bond → Bool | v ∈ cluster ω u} :=
      (Bridge.measurable_cluster u) (measurableSet_mem v)
    have h := Measure.map_apply hm hE
      (μ := (percolationMeasure L s).prod (percolationMeasure L (t - s)))
    rw [Auxiliary59.superposition_law L s t hst, Auxiliary13.percolationMeasure_mem_cluster] at h
    exact ENNReal.toReal_mono (twoPoint_ne_top L t (v - u))
      ((measure_mono (fun p hp => hEvent A (shift C z) u v p hp)).trans_eq h.symm)
  unfold Auxiliary77.majorant
  split_ifs
  · rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A.1)]
    · apply Finset.sum_le_sum
      intro x _
      rw [← (Equiv.addRight z).tsum_eq]
      simp only [Equiv.coe_addRight, Auxiliary77.attach_shift]
      rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L C.1)]
      · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hp x (y + z)) (Auxiliary257.attachWeight_nonneg ..))
          (Auxiliary257.attachWeight_nonneg ..)
      · intro y hy
        simp [Auxiliary77.attachWeight_zero_of_notMem L C.1 y hy]
    · intro x hx
      simp [Auxiliary77.attachWeight_zero_of_notMem L A.1 x hx]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
        (Auxiliary257.attachWeight_nonneg ..)

theorem plus_le_one {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Shape → Shape → ℝ}
    (hF : ∀ A C, 0 ≤ F A C)
    (h : ∀ A C z, F A (shift C z) ≤ Auxiliary77.majorant L β A C z)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    ‖(∑' z : Site, mFourier z k * (F A (shift C z) : ℂ)) /
      ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)‖ ≤ 1 := by
  have hc : 0 < chiReal L β * (A.1.card : ℝ) * C.1.card :=
    mul_pos (mul_pos (chiReal_pos (by simpa using hβ)) (Nat.cast_pos.mpr A.2.card_pos))
      (Nat.cast_pos.mpr C.2.card_pos)
  let u (z : Site) := mFourier z k * (F A (shift C z) : ℂ)
  have hu (z : Site) : ‖u z‖ ≤ Auxiliary77.majorant L β A C z := by
    simpa [u, norm_mul, Auxiliary77.phase_norm, Complex.norm_real, Real.norm_of_nonneg (hF A _)]
      using h A C z
  have hm := Auxiliary77.majorant_summable hβ A C
  have hs := hm.of_nonneg_of_le (fun z => norm_nonneg (u z)) hu
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ hc, one_mul]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hu hm).trans_eq
    (Auxiliary77.majorant_total hL hβ A C))

theorem connection_of_live_path (U : Finset Site)
    (p : (Bond → Bool) × (Bond → Bool)) {live : Shape → Prop}
    (hlive : ∀ B, live B → (B.1 : Set Site) ∈ clustersOff U p.1)
    {A B : Shape} (hA : live A)
    (hpath : Relation.ReflTransGen (fun B E => live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1,
      ∃ hxy : x ≠ y, p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) A B)
    {u v : Site} (hu : u ∈ A.1) (hv : v ∈ B.1) :
    v ∈ cluster (fun e => p.1 e || p.2 e) u := by
  let ω : Bond → Bool := fun e => p.1 e || p.2 e
  have hc {D : Shape} (hD : live D) {x y : Site} (hx : x ∈ D.1) (hy : y ∈ D.1) :
      y ∈ cluster ω x := by
    obtain ⟨r, hr, he⟩ := hlive D hD
    have hmono : closeAt U p.1 ≤ ω := (Auxiliary13.closeAt_le U p.1).trans fun e => by
      cases he : p.1 e <;> simp [ω, he]
    have hx' : x ∈ cluster (closeAt U p.1) r := he.symm ▸ Finset.mem_coe.mpr hx
    have hy' : y ∈ cluster (closeAt U p.1) r := he.symm ▸ Finset.mem_coe.mpr hy
    exact (isUpperSet_connection x y) hmono
      (((mem_cluster_comm _ _ _).mp hx').trans hy')
  revert hv
  induction hpath generalizing v with
  | refl => exact fun hv => hc hA hu hv
  | tail _ hstep ih =>
    obtain ⟨_, hE, x, hx, y, hy, hxy, he⟩ := hstep
    exact fun hv => (ih hx).trans ((Relation.ReflTransGen.single
      ⟨hxy, by simp [he]⟩).trans (hc hE hy hv))

noncomputable def squareMass {ι : Type*} (w : ι → ℝ) (v : ι → ℂ) : ℝ≥0∞ :=
  ∑' A, ENNReal.ofReal (w A) * ‖v A‖ₑ ^ 2

noncomputable def kernelMass {ι : Type*} (w : ι → ℝ) (K : ι → ι → ℂ) : ℝ≥0∞ :=
  ∑' A, ENNReal.ofReal (w A) * squareMass w (K A)

theorem kernelMass_eq {ι : Type*} {w : ι → ℝ} (hw : ∀ A, 0 ≤ w A)
    (K : ι → ι → ℂ) :
    kernelMass w K = ∑' A, ∑' B, ENNReal.ofReal (w A * w B) * ‖K A B‖ₑ ^ 2 := by
  apply tsum_congr
  intro A
  rw [squareMass, ← ENNReal.tsum_mul_left]
  simp_rw [← mul_assoc, ← ENNReal.ofReal_mul (hw A)]

theorem squareMass_smul {ι : Type*} (w : ι → ℝ) (v : ι → ℂ) (c : ℂ) :
    squareMass w (fun A => c * v A) = ‖c‖ₑ ^ 2 * squareMass w v := by
  simp_rw [squareMass, eNorm_mul, mul_pow, mul_left_comm (ENNReal.ofReal _) (‖c‖ₑ ^ 2),
    ENNReal.tsum_mul_left]

private theorem row_cs {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {u v : ι → ℂ} (hu : sqIntegrable w u) (hv : sqIntegrable w v) :
    ‖∑' j, (w j : ℂ) * u j * v j‖ ^ 2 ≤
      (∑' j, w j * ‖u j‖ ^ 2) * (∑' j, w j * ‖v j‖ ^ 2) := by
  let a (j : ι) := Real.sqrt (w j) * ‖u j‖
  let b (j : ι) := Real.sqrt (w j) * ‖v j‖
  have ha (j : ι) : a j ^ (2 : ℝ) = w j * ‖u j‖ ^ 2 := by
    simp only [Real.rpow_two, a, mul_pow, Real.sq_sqrt (hw j)]
  have hb (j : ι) : b j ^ (2 : ℝ) = w j * ‖v j‖ ^ 2 := by
    simp only [Real.rpow_two, b, mul_pow, Real.sq_sqrt (hw j)]
  have he (j : ι) : ‖(w j : ℂ) * u j * v j‖ = a j * b j := by
    simp only [a, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw j), mul_assoc]
  obtain ⟨hs, hc⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (Real.HolderConjugate.two_two) (f := a) (g := b) (fun _ => by dsimp [a]; positivity)
    (fun _ => by dsimp [b]; positivity) (by simpa only [ha] using (show Summable _ from hu))
    (by simpa only [hb] using (show Summable _ from hv))
  simp_rw [ha, hb, ← Real.sqrt_eq_rpow, ← he] at hc
  have h := (norm_tsum_le_tsum_norm (hs.congr fun j => (he j).symm)).trans hc
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun j => mul_nonneg (hw j) (sq_nonneg _)),
    Real.sq_sqrt (tsum_nonneg fun j => mul_nonneg (hw j) (sq_nonneg _))]

theorem hs_bound {ι : Type*} {w : ι → ℝ} (hw : ∀ A, 0 ≤ w A)
    {K : ι → ι → ℂ} {v : ι → ℂ} (hv : squareMass w v ≤ 1) (hK : kernelMass w K ≠ ⊤) :
    squareMass w (operate w K v) ≤ kernelMass w K := by
  obtain ⟨hsv, hev⟩ := weighted_square_eq hw (hv.trans_lt ENNReal.one_lt_top).ne
  unfold squareMass kernelMass
  apply tsum_le_tsum
  intro A
  rcases (hw A).eq_or_lt with hA | hA
  · simp [← hA]
  have hrow : squareMass w (K A) ≠ ⊤ := by
    have h := ne_top_of_le_ne_top hK (le_tsum _ A)
    exact fun he => h (by rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne'])
  obtain ⟨hsK, heK⟩ := weighted_square_eq hw hrow
  have hv' : (∑' j, w j * ‖v j‖ ^ 2) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [hev, ENNReal.ofReal_one]
    exact hv
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [squareMass, ← heK, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (row_cs hw hsK hsv).trans (mul_le_of_le_one_right
    (tsum_nonneg fun j => mul_nonneg (hw j) (sq_nonneg _)) hv')

theorem squareMass_sub_add {ι : Type*} (w : ι → ℝ) (u v g : ι → ℂ) :
    squareMass w (fun A => g A + v A - u A) ≤
      3 * (squareMass w g + squareMass w v + squareMass w u) := by
  unfold squareMass
  rw [← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro A
  beta_reduce
  rw [← mul_add, ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply ENNReal.ofReal_le_ofReal
  have ht := (norm_sub_le (g A + v A) (u A)).trans
    (add_le_add_left (norm_add_le (g A) (v A)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  nlinarith [sq_nonneg (‖g A‖ - ‖v A‖), sq_nonneg (‖g A‖ - ‖u A‖),
    sq_nonneg (‖v A‖ - ‖u A‖)]

theorem energy_eq {χ : ℝ} (hχ : 0 < χ) (w : Shape → ℝ) (hw : ∀ A, 0 ≤ w A)
    (F : Shape → ℂ) :
    (∑' A : Shape, ENNReal.ofReal (w A * χ / (A.1.card : ℝ) ^ 2) *
      ‖(A.1.card : ℂ) * F A‖ₑ ^ 2) = ENNReal.ofReal χ * squareMass w F := by
  rw [squareMass, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro A
  have hc : (0 : ℝ) < A.1.card := Nat.cast_pos.mpr A.2.card_pos
  have hn : ‖(A.1.card : ℂ)‖ = (A.1.card : ℝ) := by simp
  rw [eNorm_mul, mul_pow, ← ofReal_norm, hn, ← ENNReal.ofReal_pow hc.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hw A) hχ.le) (sq_nonneg _)),
    ← mul_assoc, ← ENNReal.ofReal_mul hχ.le, div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne'), mul_comm (w A) χ]

theorem back_decompose {ι : Type*} {w : ι → ℝ} (hw : ∀ A, 0 ≤ w A)
    (hwt : HasSum w 1) {v : ι → ℂ} (hv : sqIntegrable w v) {Q P : ι → ι → ℂ}
    (hQ : ∀ A C, ‖Q A C‖ ≤ 1) (hP : ∀ A C, ‖P A C‖ ≤ 1)
    (coeff : ι → ι → ℝ) (support : ι → Finset ι)
    (hc : ∀ A D, D ∉ support A → coeff A D = 0) (A : ι) :
    operate w Q v A =
      (∑' D, (coeff A D : ℂ) * operate w P v D) +
      operate w (fun A C => ∑' D, (coeff A D : ℂ) * (Q D C - P D C)) v A -
      operate w (fun A C => (∑' D, (coeff A D : ℂ) * Q D C) - Q A C) v A := by
  have hfinite (F : ι → ℂ) :
      (∑' D, (coeff A D : ℂ) * F D) = ∑ D ∈ support A, (coeff A D : ℂ) * F D :=
    tsum_eq_sum fun D hD => by simp [hc A D hD]
  have hq (D : ι) := (Auxiliary77.row_abs hw hwt hQ hv D).of_norm
  have hp (D : ι) := (Auxiliary77.row_abs hw hwt hP hv D).of_norm
  have hfQ : Summable fun C => ∑ D ∈ support A,
      (coeff A D : ℂ) * ((w C : ℂ) * Q D C * v C) :=
    summable_sum fun D _ => (hq D).mul_left _
  have hfP : Summable fun C => ∑ D ∈ support A,
      (coeff A D : ℂ) * ((w C : ℂ) * P D C * v C) :=
    summable_sum fun D _ => (hp D).mul_left _
  simp only [operate, hfinite]
  have h1 (C : ι) : (w C : ℂ) *
      (∑ D ∈ support A, (coeff A D : ℂ) * (Q D C - P D C)) * v C =
      (∑ D ∈ support A, (coeff A D : ℂ) * ((w C : ℂ) * Q D C * v C)) -
      (∑ D ∈ support A, (coeff A D : ℂ) * ((w C : ℂ) * P D C * v C)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    ring
  have h2 (C : ι) : (w C : ℂ) * ((∑ D ∈ support A, (coeff A D : ℂ) * Q D C) - Q A C) * v C =
      (∑ D ∈ support A, (coeff A D : ℂ) * ((w C : ℂ) * Q D C * v C)) -
      (w C : ℂ) * Q A C * v C := by
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1, h2, hfQ.tsum_sub hfP, hfQ.tsum_sub (hq A),
    Summable.tsum_finsetSum (fun D _ => (hp D).mul_left _), tsum_mul_left]
  ring

theorem unit_bound {ι : Type*} {w : ι → ℝ} {Q : ι → ι → ℂ} {R : ℝ≥0∞}
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ u, squareMass w u = 1 → squareMass w (operate w Q u) ≤ R)
    (v : ι → ℂ) (hv : squareMass w v ≤ 1) :
    squareMass w (operate w Q v) ≤ R := by
  let m := squareMass w v
  by_cases hz : m = 0
  · have h (j : ι) : w j = 0 ∨ v j = 0 := by
      have hj := le_tsum (fun j => ENNReal.ofReal (w j) * ‖v j‖ₑ ^ 2) j
      change _ ≤ m at hj
      rw [hz, le_zero_iff, mul_eq_zero, pow_eq_zero_iff (by decide), eNorm_eq_zero] at hj
      exact hj.imp (fun h => le_antisymm (ENNReal.ofReal_eq_zero.mp h) (hw j)) id
    have he (A : ι) : operate w Q v A = 0 := by
      unfold operate
      exact (tsum_congr fun j => by rcases h j with hj | hj <;> simp [hj]).trans tsum_zero
    simp [squareMass, he]
  have hf : m ≠ ⊤ := (hv.trans_lt ENNReal.one_lt_top).ne
  let c : ℂ := (Real.sqrt m.toReal : ℝ)
  have hc : ‖c‖ₑ ^ 2 = m := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  have hc0 : c ≠ 0 := fun h => hz (by simpa [h] using hc.symm)
  let u (j : ι) := c⁻¹ * v j
  have hunit : squareMass w u = 1 := by
    have hi : ‖c⁻¹‖ₑ = ‖c‖ₑ⁻¹ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_inv, ENNReal.ofReal_inv_of_pos
        (norm_pos_iff.mpr hc0)]
    rw [show squareMass w u = ‖c⁻¹‖ₑ ^ 2 * m from squareMass_smul w v c⁻¹,
      hi, ← ENNReal.inv_pow, hc, ENNReal.inv_mul_cancel hz hf]
  have he (A : ι) : operate w Q v A = c * operate w Q u A := by
    unfold operate
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp only [u]
    calc
      _ = (c * c⁻¹) * ((w j : ℂ) * Q A j * v j) := by rw [mul_inv_cancel₀ hc0, one_mul]
      _ = _ := by ring
  rw [show operate w Q v = (fun A => c * operate w Q u A) from funext he,
    squareMass_smul, hc]
  calc
    _ ≤ m * R := mul_le_mul' le_rfl (hu u hunit)
    _ ≤ 1 * R := mul_le_mul' hv le_rfl
    _ = R := one_mul _

open Set

private theorem meas_expect (L : ℕ) (F : ℝ≥0 → (Bond → Bool) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => ∫⁻ ω, F b ω ∂percolationMeasure L b := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 Site → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : ℝ≥0 × (Sym2 Site → unitInterval) | (p.2 e : ℝ) ≤ (q p.1 e : ℝ)}
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let ν := Measure.infinitePi fun _ : Sym2 Site => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = ν.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  convert (hF.comp (measurable_fst.prodMk hm)).lintegral_prod_right' (ν := ν) using 1
  funext b
  rw [hμ, lintegral_map (show Measurable (F b) from hF.comp measurable_prodMk_left)
    (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)]
  rfl

theorem meas_chi (L : ℕ) : Measurable (chiReal L) :=
  ((show Monotone (susceptibility L) from fun _ _ h => susceptibility_mono L h).measurable
    |>.ennreal_toReal).comp measurable_real_toNNReal

theorem meas_G (L : ℕ) : Measurable (flowG L) := by
  have hd : Measurable fun b => derivWithin (chiReal L) (Ici 0) b := by
    classical
    have heq : (fun b => derivWithin (chiReal L) (Ici 0) b) =
        fun b => if b = 0 then derivWithin (chiReal L) (Ici 0) 0 else
          if 0 < b then deriv (chiReal L) b else 0 := by
      funext b
      split_ifs with h hp
      · subst b
        rfl
      · exact derivWithin_of_mem_nhds (Ici_mem_nhds hp)
      · exact derivWithin_zero_of_notMem_closure (by simpa using lt_of_le_of_ne (le_of_not_gt hp) h)
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite measurableSet_Ioi (measurable_deriv _) measurable_const)
  exact hd.div ((meas_chi L).pow_const 2)

theorem measurable_probability (L : ℕ) {E : Set (Bond → Bool)} (hE : MeasurableSet E) :
    Measurable (fun b : ℝ => percolationMeasure L b.toNNReal E) := by
  have h := meas_expect L (fun _ => E.indicator fun _ => (1 : ℝ≥0∞))
    ((measurable_const.indicator hE).comp measurable_snd)
  have h' : Measurable (fun b : ℝ≥0 => percolationMeasure L b E) := by
    simpa only [lintegral_indicator_const hE, one_mul] using h
  exact h'.comp measurable_real_toNNReal

theorem finite_exterior_row {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑' B : Finset Site, percolationMeasure L b {ω | (B : Set Site) ∈ clustersOff A ω} *
      ((B.card : ℝ≥0∞) * mergeRate L A B)) = attachMoment L b A 1 := by
  classical
  let F (B : Set Site) : ℝ≥0∞ := (B.encard : ℝ≥0∞) * mergeRate L A B
  let f (B : Finset Site) (ω : Bond → Bool) : ℝ≥0∞ :=
    {ω' | (B : Set Site) ∈ clustersOff A ω'}.indicator (fun _ => F B) ω
  rw [← Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L b A]
  have h (B : Finset Site) : Measurable (f B) :=
    measurable_const.indicator (Auxiliary45.measurableSet_mem_clustersOff A B)
  trans ∫⁻ ω, ∑' B, f B ω ∂percolationMeasure L b
  · rw [lintegral_tsum fun B => (h B).aemeasurable]
    apply tsum_congr
    intro B
    simp only [f, lintegral_indicator_const (Auxiliary45.measurableSet_mem_clustersOff A B), F,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact mul_comm _ _
  · apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    have he (B : Set Site) (hB : B ∈ clustersOff A ω) : B.Finite := by
      obtain ⟨x, hx, rfl⟩ := hB
      exact (hw x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le A ω) hy)
    let H (B : Set Site) := if B.Finite then F B else 0
    have hh := Auxiliary45.tsum_clustersOff_eq_finset A ω H (fun B hB => ite_eq_right hB)
    refine ((tsum_congr fun B => ?_).trans hh.symm).trans (tsum_congr fun B => ?_)
    · simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, H, Finset.finite_toSet, ite_eq_left]
    · exact ite_eq_left (he B.1 B.2)

end Auxiliary121

end Z6
