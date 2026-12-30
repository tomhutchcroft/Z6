module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ChiDivergence
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.Generator
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.SmallFrequency
import Z6.Model.CriticalFinite
import Z6.Model.Monotonicity
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Uniform second-moment error of the seed transform

The seed displacement transform factors into a transported mark and the conjugate of the earlier
mark. The earlier mark's defect is controlled by the fourth displacement moment.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Vec := EuclideanSpace ℝ (Fin 6)

-- The phase calculation follows the finite-cluster measure proof in Z6.Defs.Sec10.
private theorem rescaled_phase {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) (x : Site) :
    mFourier x (fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) =
      Complex.exp ((inner ℝ w (ξ⁻¹ • latticeEuclid x) : ℝ) * Complex.I) := by
  rw [real_inner_comm]
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

private theorem rescaled_frequency_le {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) :
    torusFreqNorm (fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) ≤ ‖w‖ / ξ := by
  let a := 2 * Real.pi * ξ
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
    by_cases hx : |x| ≤ (1 : ℝ) / 2
    · exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hx)).le
    · exact (show ‖(x : UnitAddCircle)‖ ≤ (1 : ℝ) / 2 by
        simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := (x : UnitAddCircle))
          (show (1 : ℝ) ≠ 0 from one_ne_zero))).trans (le_of_not_ge hx)
  unfold torusFreqNorm
  change 2 * Real.pi * √(∑ i, ‖((w i / a : ℝ) : UnitAddCircle)‖ ^ 2) ≤ _
  calc
    _ ≤ 2 * Real.pi * √(∑ i, |w i / a| ^ 2) := by
      gcongr with i
      exact hnorm _
    _ = ‖w‖ / ξ := by
      simp only [sq_abs, div_pow, ← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun i _ =>
        sq_nonneg (w i)), Real.sqrt_sq ha.le]
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp only [a]
      have := Real.pi_ne_zero
      field_simp

private theorem rescaled_phase_defect {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) (hw : ‖w‖ ≤ 1)
    (x : Site) :
    1 - (mFourier x (fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle))).re ≤
      ‖latticeEuclid x‖ ^ 2 / (2 * ξ ^ 2) := by
  rw [rescaled_phase hξ, Complex.exp_ofReal_mul_I_re]
  have hi := abs_real_inner_le_norm w (ξ⁻¹ • latticeEuclid x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hξ.le)] at hi
  have hle : |inner ℝ w (ξ⁻¹ • latticeEuclid x)| ≤ ‖latticeEuclid x‖ / ξ :=
    hi.trans (by simpa [div_eq_mul_inv, mul_comm] using
      (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hξ.le)
        (norm_nonneg (latticeEuclid x))) hw))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs, div_pow] at hs
  rw [show 2 * ξ ^ 2 = ξ ^ 2 * 2 by ring, ← div_div]
  linarith only [hs, Real.one_sub_sq_div_two_le_cos
    (x := inner ℝ w (ξ⁻¹ • latticeEuclid x))]

private theorem mark_defect {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) (hw : ‖w‖ ≤ 1)
    {A : Finset Site} (hA : A.Nonempty) :
    1 - ‖fourierMark (fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) (A : Set Site)‖ ^ 2
      ≤ (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2) / ((A.card : ℝ) ^ 2 * (2 * ξ ^ 2)) := by
  let θ : UnitAddTorus (Fin 6) := fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  change 1 - ‖fourierMark θ (A : Set Site)‖ ^ 2 ≤ _
  rw [fourierMark, Finset.tsum_subtype' A (fun x => mFourier x θ)]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_natCast]
  rw [Auxiliary23.norm_sum_mFourier_sq]
  have hsum := Finset.sum_le_sum (s := A) fun u _ =>
    Finset.sum_le_sum (s := A) fun v _ => rescaled_phase_defect hξ w hw (v - u)
  change (∑ u ∈ A, ∑ v ∈ A, (1 - (mFourier (v - u) θ).re)) ≤ _ at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_div] at hsum
  rw [← sq] at hsum
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos ha) (by positivity))).2
  have hscaled := (le_div_iff₀ (show 0 < 2 * ξ ^ 2 by positivity)).mp hsum
  convert hscaled using 1
  field_simp [ha.ne']

private theorem later_mass_finite {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    (∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) < ⊤ := by
  have h := Auxiliary52.row_finite hs ht hA
  rw [Auxiliary52.row_total L s t hA, ← Auxiliary52.posOp_one L s t hA] at h
  simp only [Auxiliary52.posOp, Pi.one_apply, mul_one] at h
  have hχs : susceptibility L s ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
  have hχt : susceptibility L t ≠ ⊤ := (susceptibility_lt_top ht).ne
  have hcoef : susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞)) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hχs, ENNReal.mul_ne_top hχt (ENNReal.natCast_ne_top _)⟩
  by_contra! hi
  rw [top_le_iff.mp hi, ENNReal.mul_top hcoef] at h
  exact h rfl

private theorem seed_transform_mul_mark {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L t) (w : Vec) {A : Finset Site} (hA : A.Nonempty) :
    let θ : UnitAddTorus (Fin 6) := fun i => ((w i / (2 * Real.pi * corrLength L t) : ℝ) :
      UnitAddCircle)
    (∫ P, Complex.exp ((inner ℝ w P : ℝ) * Complex.I) ∂seedMeasure L s t A) =
      Auxiliary52.cOp L s t (fourierMark θ) A * conj (fourierMark θ (A : Set Site)) := by
  intro θ
  classical
  let f (v : Site) : ℂ := mFourier v θ
  let J (v : Site) : ℂ := (futureJoinProb L s t A v).toReal • f v
  have hmass := later_mass_finite hs ht hA
  have hnorm : (∫⁻ q, ∑' v : Auxiliary52.later A q, ‖f v‖ₑ ∂Auxiliary52.seedLaw L s t) < ⊤ := by
    refine (lintegral_mono fun q => ?_).trans_lt hmass
    rw [Auxiliary52.mass, ← ENNReal.tsum_set_one]
    exact tsum_le_tsum fun v => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (Auxiliary23.norm_mFourier_apply_le _ _)
  have hsum : Summable J := Auxiliary57.summable_futureJoinProb_mark L s t A f hnorm
  have hinter : (∫ q, (Auxiliary52.mass (Auxiliary52.later A q)).toReal •
        fourierMark θ (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) = ∑' v, J v := by
    rw [← (Auxiliary57.integrable_later_mark_and_integral L s t A f hnorm).2.2]
    refine integral_congr_ae ?_
    have hmeas : Measurable fun q => Auxiliary52.mass (Auxiliary52.later A q) :=
      Bridge.measurable_coe_encard.comp (Auxiliary64.measurable_single A)
    filter_upwards [ae_lt_top hmeas hmass.ne] with q hq
    exact Auxiliary2966.mass_smul_fourierMark θ _ (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hq.ne))
  let c : ℂ := ((chiReal L s / (chiReal L t * (A.card : ℝ) ^ 2) : ℝ) : ℂ)
  let g (u : A) : ℂ := c * conj (f u)
  have hprod : Summable (fun p : A × Site => g p.1 * J p.2) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun p => norm_nonneg (g p.1 * J p.2))).mpr
      ⟨fun u => (hsum.mul_left (g u)).norm, Summable.of_finite⟩
  have hweights (p : A × Site) :
      susceptibility L s * futureJoinProb L s t A p.2 /
        (susceptibility L t * (A.card : ℝ≥0∞) ^ 2) ≠ ⊤ := by
    refine ENNReal.div_ne_top (ENNReal.mul_ne_top (susceptibility_lt_top hs).ne ?_) ?_
    · unfold futureJoinProb
      exact measure_ne_top _ _
    · have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
      exact mul_ne_zero (zero_lt_one.trans_le (one_le_susceptibility L t)).ne' (pow_ne_zero _ ha)
  rw [seedMeasure, integral_sum_dirac hweights]
  calc
    _ = ∑' p : A × Site, g p.1 * J p.2 := by
      apply tsum_congr
      intro p
      rw [← rescaled_phase hξ w, sub_eq_add_neg, mFourier_add, mFourier_neg]
      simp only [g, J, f, c, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_natCast, ← chiReal_coe, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = (∑' v, J v) * (c * conj (∑' u : A, f u)) := by
      rw [hprod.tsum_prod]
      simp only [tsum_mul_left, tsum_fintype, g, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl fun u _ => ?_
      ring
    _ = _ := by
      rw [Auxiliary52.cOp, hinter]
      simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.real_smul, map_mul, map_inv₀,
        Complex.conj_ofReal, c]
      change _ = _ * ((↑(A.card : ℝ) : ℂ)⁻¹ * conj (∑' u : A, f u))
      push_cast
      have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
      field_simp

private theorem subcritical_of_positive_time {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : 0 < flowTime L b) : (b : ℝ≥0∞) < criticalIntensity L := by
  by_contra! h
  have hcrit := (chi_divergence_of_inputs
    (finite_volume_tree_bound_of_inputs
      (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
      (fun L b A x _ hE => cluster_conditioning_indep L b A x hE)) hL).2.1
  have hle : (criticalIntensity L).toNNReal ≤ b := ENNReal.coe_le_coe.mp (by
    rwa [ENNReal.coe_toNNReal (criticalIntensity_lt_top L hL).ne])
  have htop := susceptibility_mono L hle
  rw [hcrit, top_le_iff] at htop
  simp [flowTime_coe, htop] at hb

private theorem entry_coupling_lt_one (c₀ : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ L ≥ N, c₀⁻¹ * entryJ L < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt c₀⁻¹
  refine ⟨max 1 n, le_max_left _ _, fun L hL => ?_⟩
  have hl : 1 ≤ L := (le_max_left _ _).trans hL
  have hcount : n ≤ rangeCount L :=
    ((le_max_right _ _).trans hL).trans ((by omega : L ≤ 2 * L).trans (two_mul_le_rangeCount L))
  have hp : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hl
  rw [entryJ, ← div_eq_mul_inv, div_lt_iff₀ hp, one_mul]
  exact hn.trans_le (by exact_mod_cast hcount)

private theorem sigmaMoment_nonneg_of_subcritical {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) : 0 ≤ sigmaMoment L b p := by
  unfold sigmaMoment
  refine tsum_nonneg fun x => mul_nonneg (pow_nonneg (norm_nonneg _) _) ?_
  have hmono : Monotone (fun β : ℝ => (twoPoint L β.toNNReal x).toReal) := by
    intro β γ h
    apply ENNReal.toReal_mono (twoPoint_ne_top _ _ _)
    rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
    refine lintegral_cluster_mono L (Real.toNNReal_le_toNNReal h)
      (measurable_one.indicator (measurableSet_mem x)) ?_
    intro A B hAB
    by_cases hx : x ∈ A
    · simp [hx, hAB hx]
    · simp [hx]
  exact div_nonneg (hmono.monotoneOn (Set.Ici 0)).derivWithin_nonneg
    (mul_nonneg (flowG_nonneg (by simpa using hb)) (sq_nonneg _))

private noncomputable def pairMoment (p : ℕ) (A : Finset Site) : ℝ :=
  (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ p) / (A.card : ℝ) ^ 2

private theorem pairMoment_nonneg (p : ℕ) (A : Finset Site) : 0 ≤ pairMoment p A := by
  unfold pairMoment
  exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    pow_nonneg (norm_nonneg _) _) (sq_nonneg _)

private theorem pairMoment_sq_le {A : Finset Site} (hA : A.Nonempty) :
    pairMoment 2 A ^ 2 ≤ pairMoment 4 A := by
  classical
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ A)
    (fun uv => ‖latticeEuclid (uv.1 - uv.2)‖ ^ 2) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, ← pow_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_product, Nat.cast_mul, Finset.sum_product] at hC
  unfold pairMoment
  calc
    _ = (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ 2 / (A.card : ℝ) ^ 4 := by
      rw [div_pow, ← pow_mul]
    _ ≤ _ := by
      apply (div_le_iff₀ (pow_pos ha _)).mpr
      convert hC using 1
      field_simp [ha.ne']

private theorem ofReal_pairMoment (p : ℕ) (A : Finset Site) :
    ENNReal.ofReal (pairMoment p A) =
      ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [pairMoment]
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [pairMoment, ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha),
    ENNReal.ofReal_pow ha.le, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ =>
    pow_nonneg (norm_nonneg (latticeEuclid (u - v))) p)]
  congr 1
  exact Finset.sum_congr rfl fun u _ =>
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)

private theorem aux21_phi_le_one {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L b θ ≤ 1 := by
  have h := Auxiliary265.nsq_fourierMark_le_one hb θ
  rw [(Auxiliary265.nsq_fourierMark hb θ).1] at h
  exact ENNReal.ofReal_le_one.mp h

private theorem transform_sq_le {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L t) (hL : 1 ≤ L) (w : Vec) (hw : ‖w‖ ≤ 1)
    (v : ℝ) (hv : xiSqReal L s / corrLength L t ^ 2 ≤ v)
    {A : Finset Site} (hA : A.Nonempty) :
    let θ : UnitAddTorus (Fin 6) := fun i => ((w i / (2 * Real.pi * corrLength L t) : ℝ) :
      UnitAddCircle)
    11 / 12 ≤ phi L s θ → 11 / 12 ≤ phi L t θ →
    ‖(∫ P, Complex.exp ((inner ℝ w P : ℝ) * Complex.I) ∂seedMeasure L s t A) -
      (phi L t θ : ℂ)‖ₑ ^ 2 ≤
      4 * (‖Auxiliary52.cOp L s t (fourierMark θ) A -
        (phi L t θ / phi L s θ : ℝ) * fourierMark θ (A : Set Site)‖ₑ ^ 2 +
        (ENNReal.ofReal (corrLength L t ^ 4))⁻¹ * ENNReal.ofReal (pairMoment 4 A) +
        ENNReal.ofReal (v ^ 2)) := by
  intro θ hφs hφt
  let ξ := corrLength L t
  let x := fourierMark θ (A : Set Site)
  let y := Auxiliary52.cOp L s t (fourierMark θ) A
  let r := phi L t θ / phi L s θ
  let u := pairMoment 2 A / ξ ^ 2
  let e := ‖y - (r : ℂ) * x‖
  have hv0 : 0 ≤ v := (div_nonneg (xiSqReal_nonneg _ _) (sq_nonneg _)).trans hv
  have hu0 : 0 ≤ u := div_nonneg (pairMoment_nonneg _ _) (sq_nonneg _)
  have hx := Auxiliary2966.norm_fourierMark_le_one θ (A : Set Site) A.finite_toSet
  have hφs0 : 0 < phi L s θ := by linarith
  have hr : 0 ≤ r := div_nonneg (by linarith) hφs0.le
  have hr2 : r ≤ 2 := (div_le_iff₀ hφs0).mpr (by linarith [aux21_phi_le_one ht θ])
  have hθ : torusFreqNorm θ ≤ 1 / ξ :=
    (rescaled_frequency_le hξ w).trans (div_le_div_of_nonneg_right hw hξ.le)
  have hθ0 : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hφdef : 1 - phi L s θ ≤ v / 12 := calc
    _ ≤ torusFreqNorm θ ^ 2 * xiSqReal L s / 12 := one_sub_phi_le hL hs θ
    _ ≤ (1 / ξ) ^ 2 * xiSqReal L s / 12 := by
      gcongr
      exact xiSqReal_nonneg _ _
    _ = (xiSqReal L s / ξ ^ 2) / 12 := by ring
    _ ≤ _ := by gcongr
  have hxdef : 1 - ‖x‖ ^ 2 ≤ u / 2 := by
    have hh := mark_defect hξ w hw hA
    rw [Finset.sum_comm] at hh
    calc
      _ ≤ (∑ a ∈ A, ∑ b ∈ A, ‖latticeEuclid (a - b)‖ ^ 2) /
          ((A.card : ℝ) ^ 2 * (2 * ξ ^ 2)) := hh
      _ = _ := by dsimp only [u, pairMoment]; ring
  have habs : |‖x‖ ^ 2 - phi L s θ| ≤ v / 12 + u / 2 := calc
    _ = |(1 - phi L s θ) - (1 - ‖x‖ ^ 2)| := by congr 1; ring
    _ ≤ |1 - phi L s θ| + |1 - ‖x‖ ^ 2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (aux21_phi_le_one hs θ)),
        abs_of_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2))]
      exact add_le_add hφdef hxdef
  have hprod : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrt : r * phi L s θ = phi L t θ := div_mul_cancel₀ _ hφs0.ne'
  have heq : y * conj x - (phi L t θ : ℂ) =
      (y - (r : ℂ) * x) * conj x + ((r * (‖x‖ ^ 2 - phi L s θ) : ℝ) : ℂ) := calc
    _ = (y - (r : ℂ) * x) * conj x + (r : ℂ) * (x * conj x) - (phi L t θ : ℂ) := by ring
    _ = _ := by rw [hprod, Complex.ofReal_mul, Complex.ofReal_sub, ← hrt, Complex.ofReal_mul]; ring
  have htri : ‖y * conj x - (phi L t θ : ℂ)‖ ≤ e + u + v := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    have hfirst : e * ‖x‖ ≤ e := mul_le_of_le_one_right (norm_nonneg _) hx
    have hsecond := mul_le_mul hr2 habs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    change e * ‖x‖ + r * |‖x‖ ^ 2 - phi L s θ| ≤ e + u + v
    linarith only [hfirst, hsecond, hv0]
  have hu : u ^ 2 ≤ (ξ ^ 4)⁻¹ * pairMoment 4 A := by
    dsimp only [u]
    rw [div_pow, ← pow_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pairMoment_sq_le hA) (by positivity)
  have hsq : ‖y * conj x - (phi L t θ : ℂ)‖ ^ 2 ≤
      4 * (e ^ 2 + (ξ ^ 4)⁻¹ * pairMoment 4 A + v ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    nlinarith only [hu, sq_nonneg (e - u), sq_nonneg (u - v), sq_nonneg (e - v),
      sq_nonneg e, sq_nonneg u, sq_nonneg v]
  have hsq' := ENNReal.ofReal_le_ofReal hsq
  have hM : 0 ≤ (ξ ^ 4)⁻¹ * pairMoment 4 A :=
    mul_nonneg (by positivity) (pairMoment_nonneg _ _)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) hM) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) hM,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (ξ ^ 4)⁻¹),
    ENNReal.ofReal_inv_of_pos (pow_pos hξ _)] at hsq'
  rw [seed_transform_mul_mark hs ht hξ w hA]
  change ‖y * conj x - (phi L t θ : ℂ)‖ₑ ^ 2 ≤
    4 * (‖y - (r : ℂ) * x‖ₑ ^ 2 + (ENNReal.ofReal (ξ ^ 4))⁻¹ *
      ENNReal.ofReal (pairMoment 4 A) + ENNReal.ofReal (v ^ 2))
  simpa only [ENNReal.ofReal_ofNat] using hsq'

private theorem transform_sq_mean {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L t) (hL : 1 ≤ L) (w : Vec) (hw : ‖w‖ ≤ 1)
    (B m v : ℝ) (hm : 0 ≤ m) (hv : xiSqReal L s / corrLength L t ^ 2 ≤ v) :
    let θ : UnitAddTorus (Fin 6) := fun i => ((w i / (2 * Real.pi * corrLength L t) : ℝ) :
      UnitAddCircle)
    11 / 12 ≤ phi L s θ → 11 / 12 ≤ phi L t θ →
    volumeBiased L s (finLift fun A => ‖Auxiliary52.cOp L s t (fourierMark θ) A -
      (phi L t θ / phi L s θ : ℝ) * fourierMark θ (A : Set Site)‖ₑ ^ 2) ≤ ENNReal.ofReal (B ^ 2) →
    volumeBiased L s (finLift fun A => ENNReal.ofReal (pairMoment 4 A)) ≤ ENNReal.ofReal m →
    volumeBiased L s (finLift fun A =>
      ‖(∫ P, Complex.exp ((inner ℝ w P : ℝ) * Complex.I) ∂seedMeasure L s t A) -
        (phi L t θ : ℂ)‖ₑ ^ 2) ≤ ENNReal.ofReal (4 * (B ^ 2 + m / corrLength L t ^ 4 + v ^ 2)) := by
  intro θ hφs hφt hB hM
  let ξ := corrLength L t
  let E := finLift fun A : Finset Site => ‖Auxiliary52.cOp L s t (fourierMark θ) A -
    (phi L t θ / phi L s θ : ℝ) * fourierMark θ (A : Set Site)‖ₑ ^ 2
  let M₄ := finLift fun A => ENNReal.ofReal (pairMoment 4 A)
  let F := finLift fun A =>
    ‖(∫ P, Complex.exp ((inner ℝ w P : ℝ) * Complex.I) ∂seedMeasure L s t A) -
      (phi L t θ : ℂ)‖ₑ ^ 2
  have hconst : volumeBiased L s (fun _ => ENNReal.ofReal (v ^ 2)) = ENNReal.ofReal (v ^ 2) := by
    simpa only [mul_one, Auxiliary2967.vb_one hs] using
      volumeBiased_const_mul hs (ENNReal.ofReal (v ^ 2)) (fun _ => 1)
  have h := Auxiliary2967.vb_linear_bound hs F E
    (fun K => (ENNReal.ofReal (ξ ^ 4))⁻¹ * M₄ K + ENNReal.ofReal (v ^ 2)) (a := 4) (c := 4)
    (by norm_num) (by norm_num) (fun A hA => by
      simp only [F, E, M₄, finLift_coe]
      rw [← mul_add]
      simpa only [← add_assoc] using transform_sq_le hs ht hξ hL w hw v hv hA hφs hφt)
  rw [Auxiliary2967.vb_add hs, volumeBiased_const_mul hs, hconst] at h
  refine h.trans ?_
  calc
    _ ≤ 4 * ENNReal.ofReal (B ^ 2) +
        4 * ((ENNReal.ofReal (ξ ^ 4))⁻¹ * ENNReal.ofReal m + ENNReal.ofReal (v ^ 2)) := by
      gcongr
    _ = _ := by
      have hd : (ENNReal.ofReal (ξ ^ 4))⁻¹ * ENNReal.ofReal m = ENNReal.ofReal (m / ξ ^ 4) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos hξ _), div_eq_mul_inv, mul_comm]
      rw [hd, ← mul_add, ← add_assoc,
        ← ENNReal.ofReal_add (sq_nonneg _) (div_nonneg hm (by positivity)),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]

private theorem window_error_constants {d ds G h R Q S ξ : ℝ}
    (hd : 0 < d) (hds : 0 ≤ ds) (hdsd : ds ≤ 2 * d) (hG : 0 < G) (hG₂ : G ≤ 2)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hξ : 0 < ξ)
    (hS : 0 ≤ S) (hscale : S / ξ ^ 2 ≤ R * d ^ 2) :
    let C := max 16 (2 * R * Real.sqrt (Q + 2))
    4 * ((4 * h * Real.sqrt (ds / G)) ^ 2 + (Q * S ^ 2 / G) / ξ ^ 4 +
      (R * d ^ 2) ^ 2) ≤
      (C * h * Real.sqrt (d / G) + C * d ^ 2 / Real.sqrt G) ^ 2 := by
  let a := h * Real.sqrt (d / G)
  let z := d ^ 2 / Real.sqrt G
  let v := R * d ^ 2
  intro C
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
  have hB : (4 * h * Real.sqrt (ds / G)) ^ 2 ≤ 32 * a ^ 2 := calc
    _ = 16 * h ^ 2 * (ds / G) := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ ≤ 16 * h ^ 2 * (2 * d / G) := by gcongr
    _ = _ := by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hM : (Q * S ^ 2 / G) / ξ ^ 4 ≤ Q * v ^ 2 / G := calc
    _ = Q * (S / ξ ^ 2) ^ 2 / G := by rw [div_pow, ← pow_mul]; ring
    _ ≤ _ := by gcongr
  have hvG : v ^ 2 ≤ 2 * v ^ 2 / G := by
    apply (le_div_iff₀ hG).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hG₂ (sq_nonneg v)
  have hvz : v ^ 2 / G = R ^ 2 * z ^ 2 := by
    dsimp only [v, z]
    rw [div_pow, Real.sq_sqrt hG.le, mul_pow]
    ring
  have hsum : (Q * S ^ 2 / G) / ξ ^ 4 + v ^ 2 ≤ ((Q + 2) * R ^ 2) * z ^ 2 := calc
    _ ≤ Q * v ^ 2 / G + 2 * v ^ 2 / G := add_le_add hM hvG
    _ = _ := by rw [show Q * v ^ 2 / G + 2 * v ^ 2 / G = (Q + 2) * (v ^ 2 / G) by ring, hvz]; ring
  have hC₁ : 128 ≤ C ^ 2 := (by norm_num : (128 : ℝ) ≤ 16 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2)
  have hC₂ : 4 * ((Q + 2) * R ^ 2) ≤ C ^ 2 := calc
    _ = (2 * R * Real.sqrt (Q + 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  calc
    _ ≤ 128 * a ^ 2 + (4 * ((Q + 2) * R ^ 2)) * z ^ 2 := by
      linarith only [hB, hsum]
    _ ≤ C ^ 2 * a ^ 2 + C ^ 2 * z ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))
    _ ≤ (C * a + C * z) ^ 2 := by
      have hc := mul_nonneg (mul_nonneg hC (show 0 ≤ a by dsimp [a]; positivity))
        (mul_nonneg hC (show 0 ≤ z by dsimp [z]; positivity))
      nlinarith only [hc]
    _ = _ := by dsimp only [a, z]; ring

set_option linter.unusedVariables false in
/-- The stopped-window plane-wave estimate and the fourth displacement moment give the uniform squared
error bound for the seed transform. -/
theorem conditional_second_transform_error_of_inputs
    (h_conditional_second_plane_wave :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
          ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
          ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L βt ≤ 1 →
            (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → 11 / 12 ≤ phi L βl θ) ∧
            volumeBiased L βs (finLift fun A =>
                ‖((chiReal L βs / (chiReal L βt * A.card) : ℝ) : ℂ) *
                  ∫ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞).toReal : ℂ) *
                    fourierMark θ (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
                    ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs))) -
                  ((phi L βt θ / phi L βs θ : ℝ) : ℂ) * fourierMark θ (A : Set (Fin 6 → ℤ))‖ₑ ^ 2) ≤
              ENNReal.ofReal ((4 * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βs / flowG L βs)) ^ 2))
    (h_spatial_reroot :
      ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
        (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt 0 A =
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
              ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
        volumeBiased L βs (finLift fun A =>
            ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
              ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
          ENNReal.ofReal (twoPointMoment L βs p) ∧
        volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
          ENNReal.ofReal (twoPointMoment L βt p))
    (h_crude_spatial_moment_bound :
      ∀ (n : ℕ) (hn : 1 ≤ n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
              C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              (let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
              (let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
          (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
            |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
            (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
              flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
              flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
            (∀ βs : ℝ≥0, βs ≤ βt →
              flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
              let d := flowLambda L βt
              let ε := Cw * d * Real.log (1 / d)
              let h := flowTime L βt - flowTime L βs
              flowLambda L βs ≤ 2 * d ∧
              |flowG L βs / flowG L βt - 1| ≤ ε ∧
              |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
              |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
            (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
              flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
            c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
            (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
            (let p₂ := (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3)
            let E := rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
                  (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))) /
                ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
            lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
            p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ 3 * flowLambda L β) ∧
            (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := flowG L β * chiReal L β / aβ
            nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
        volumeBiased L βs (finLift fun A =>
            ‖(∫ P, Complex.exp (((inner ℝ (w) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun i => (((w) i / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs) +
            C * flowLambda L βt ^ 2 / Real.sqrt (flowG L βs)) ^ 2) := by
  obtain ⟨Np, hp⟩ := h_conditional_second_plane_wave δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C₄, Nm, hm⟩ := h_crude_spatial_moment_bound 2 (by decide) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, _, Cw, hCw, Ca, _, Nw, hwindow⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ne, hNe, he⟩ := entry_coupling_lt_one c₀
  let R := 1 + Cw
  let Q := max 0 C₄ + 2 * max 0 (K 2)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hQ : 0 ≤ Q := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (le_max_left _ _))
  refine ⟨max 16 (2 * R * Real.sqrt (Q + 2)), max (max Np Nm) (max Nw Ne), ?_⟩
  intro L hL T history βt hβt ht₀ htT βs hβsTime w hw
  have hLe : Ne ≤ L := by omega
  have hL₁ := hNe.trans hLe
  have htHalf : entryS0 L / 2 ≤ flowTime L βt := by
    linarith only [ht₀, Auxiliary269.one_le_entryS0 hL₁]
  obtain ⟨_, hwPost, hwAll⟩ := hwindow L (by omega) T history
  have hwT := hwPost βt hβt ht₀ htT
  have htData := hwAll βt hβt htHalf htT
  let d := flowLambda L βt
  let h := 2 * Real.log (1 / d)
  let ξ := corrLength L βt
  let G := flowG L βs
  let v := R * d ^ 2
  have hβt' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hβt
  have htPos : 0 < (βt : ℝ) := by linarith only [htData.1]
  have hd : 0 < d := flowLambda_pos hL₁ htPos hβt'
  have hξ : 0 < ξ := by
    apply Real.sqrt_pos.2
    exact (div_pos_iff_of_pos_right (chiReal_pos hβt')).mp (flowS_pos hL₁ htPos hβt')
  have hd₁ : d < 1 := by
    obtain ⟨b, hb, hbt, htime⟩ := Auxiliary269.exists_entry_time hL₁ hβt ht₀
    let β₀ : ℝ≥0 := ⟨b, by linarith⟩
    have h₀t : β₀ ≤ βt := hbt
    have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr h₀t).trans_lt hβt
    have h₀Half : entryS0 L / 2 ≤ flowTime L β₀ := by
      change entryS0 L / 2 ≤ flowTime L b
      rw [htime]
      linarith only [Auxiliary269.one_le_entryS0 hL₁]
    have h₀entry : flowTime L β₀ = entryS0 L := htime
    exact ((hwT.2.2.1 β₀ h₀t h₀entry.ge).2.2.2.trans
      (history.2 β₀ hβ₀ h₀Half h₀entry.le).2.2.1).trans_lt (he L hLe)
  have hh : 0 < h := by
    change 0 < 2 * Real.log (1 / d)
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hd).mpr
      (by simpa only [one_mul] using hd₁)))
  change flowTime L βs = flowTime L βt - h at hβsTime
  obtain ⟨b, _, hbHalf, hbTime⟩ := hwT.2.2.2.2
  have hsHalf : entryS0 L / 2 ≤ flowTime L βs := by rw [hβsTime, ← hbTime]; exact hbHalf
  have hsT : flowTime L βs ≤ T := by linarith only [hβsTime, hh, htT]
  have hβs := subcritical_of_positive_time hL₁
    (show 0 < flowTime L βs by linarith only [hsHalf, Auxiliary269.one_le_entryS0 hL₁])
  have hst : βs < βt := by
    by_contra! h
    linarith only [Auxiliary69.time_mono h hβs, hβsTime, hh]
  have hsData := hwAll βs hβs hsHalf hsT
  have hds : 0 < flowLambda L βs :=
    flowLambda_pos hL₁ (by linarith only [hsData.1]) (by simpa using hβs)
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hds _)).trans_le hsData.2.2.2.1
  have hG₂ : G ≤ 2 := Auxiliary69.flowG_le_two hβs hsData.1 hsData.2.2.2.2.1
  have htime : flowTime L βt - flowTime L βs = h := by linarith only [hβsTime]
  have hcomp := hwT.2.2.2.1 βs hst.le (le_of_eq htime)
  have hdComp : flowLambda L βs ≤ 2 * d := hcomp.1
  have hxiComp : |xiSqReal L βs / (ξ ^ 2 * Real.exp (-h)) - 1| ≤ Cw * d * Real.log (1 / d) := by
    simpa only [ξ, corrLength_sq, htime] using hcomp.2.2.1
  have hexp : Real.exp (-h) = d ^ 2 := by
    rw [show -h = 2 * Real.log d by simp [h, one_div, Real.log_inv],
      two_mul, Real.exp_add, Real.exp_log hd, pow_two]
  have hlog : d * Real.log (1 / d) ≤ 1 := by
    have hh' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)) hd.le
    rw [mul_sub, mul_one, mul_one_div, div_self hd.ne'] at hh'
    linarith only [hh', hd]
  have hrat : xiSqReal L βs / (ξ ^ 2 * d ^ 2) ≤ R := by
    rw [hexp] at hxiComp
    have hh' := mul_le_mul_of_nonneg_left hlog hCw.le
    dsimp [R]
    linarith only [(abs_le.mp hxiComp).2, hh']
  have hscale : xiSqReal L βs / ξ ^ 2 ≤ v := by
    apply (div_le_iff₀ (sq_pos_of_pos hξ)).mpr
    simpa only [v, mul_assoc, mul_comm (d ^ 2)] using
      (div_le_iff₀ (mul_pos (sq_pos_of_pos hξ) (sq_pos_of_pos hd))).mp hrat
  let m := Q * xiSqReal L βs ^ 2 / G
  have hm₀ : 0 ≤ m := div_nonneg (mul_nonneg hQ (sq_nonneg _)) hG.le
  have hξ4 : corrLength L βs ^ 4 = xiSqReal L βs ^ 2 := by rw [← corrLength_sq]; ring
  -- The lookback can end in the entry history or on the post-entry interval.
  have hM : twoPointMoment L βs 4 ≤ m := by
    by_cases hs₀ : entryS0 L ≤ flowTime L βs
    · have hh' := hm L (by omega) T history βs hβs hs₀ hsT
      norm_num only [Nat.reduceMul, Nat.reduceSub, pow_one, hξ4] at hh'
      refine (le_add_of_nonneg_right (sigmaMoment_nonneg_of_subcritical hβs 4)).trans
        (hh'.trans ?_)
      have hCQ : C₄ ≤ Q := (le_max_right _ _).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left _ _)))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCQ (sq_nonneg _)) hG.le
    · have hh' := (history.2 βs hβs hsHalf (le_of_not_ge hs₀)).2.2.2.2.2.2.1 2
      norm_num only [Nat.reduceMul, hξ4] at hh'
      refine hh'.trans ((le_div_iff₀ hG).mpr ?_)
      have hKQ : K 2 * G ≤ Q := calc
        _ ≤ max 0 (K 2) * G := mul_le_mul_of_nonneg_right (le_max_right _ _) hG.le
        _ ≤ max 0 (K 2) * 2 := mul_le_mul_of_nonneg_left hG₂ (le_max_left _ _)
        _ ≤ _ := by dsimp [Q]; linarith only [le_max_left 0 C₄]
      convert mul_le_mul_of_nonneg_right hKQ (sq_nonneg (xiSqReal L βs)) using 1
      ring
  let θ : UnitAddTorus (Fin 6) := fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)
  have hθ : torusFreqNorm θ * ξ ≤ 1 := calc
    _ ≤ (‖w‖ / ξ) * ξ := mul_le_mul_of_nonneg_right (rescaled_frequency_le hξ w) hξ.le
    _ = ‖w‖ := div_mul_cancel₀ _ hξ.ne'
    _ ≤ _ := hw
  obtain ⟨hφ, hplane⟩ := hp L (by omega) T history βt hβt ht₀ htT βs hβsTime θ hθ
  have hMp : volumeBiased L βs (finLift fun A => ENNReal.ofReal (pairMoment 4 A)) ≤ ENNReal.ofReal m := by
    simp_rw [ofReal_pairMoment]
    rw [(h_spatial_reroot L βs βt hst hβt 4).2.1]
    exact ENNReal.ofReal_le_ofReal hM
  refine (transform_sq_mean hβs hβt hξ hL₁ w hw (4 * h * Real.sqrt (flowLambda L βs / G))
    m v hm₀ hscale (hφ βs le_rfl hst.le) (hφ βt hst.le le_rfl) ?_ hMp).trans ?_
  · simpa only [Auxiliary52.cOp, Auxiliary52.later, Auxiliary52.mass, Auxiliary52.seedLaw, Complex.real_smul] using hplane
  · apply ENNReal.ofReal_le_ofReal
    exact window_error_constants hd hds.le hdComp hG hG₂ hh.le hR hQ hξ (xiSqReal_nonneg _ _) hscale

end Z6

end
