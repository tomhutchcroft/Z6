module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ContinuumIntegrals
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2727
private theorem reciprocal_sum (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ∑ r ∈ Finset.Ico n N, 1 / ((r : ℝ) * ((r : ℝ) + 1)) =
      (n : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih, Nat.cast_succ]
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    field_simp
    ring

/-- The hierarchy transfers a rank-boundary error to the sum of the four
path errors with a multiplier bounded uniformly by thirty times the rank squared. -/
theorem path_error_sum (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (B E x y z w : ℝ)
    (hB : 0 ≤ B) :
    let QH (r : ℕ) := (N : ℝ) * ((N : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) + 1))
    let QA (r : ℕ) :=
      ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2))
    let QK (r : ℕ) := ((N : ℝ) + 1) / ((r : ℝ) + 1)
    x ≤ QH n * B + E →
    y ≤ QA n * B + E →
    z ≤ QK n * B +
      (∑ r ∈ Finset.Ico n N, (2 * QA (r + 1) + QH r) * B) / ((n : ℝ) + 1) + E →
    w ≤ QK n * B +
      (∑ r ∈ Finset.Ico n N, 2 * QH r * B) / ((n : ℝ) + 1) + E →
    x + y + z + w ≤ 30 * (N : ℝ) ^ 2 * B + 4 * E := by
  intro QH QA QK hx hy hz hw
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn.trans hN
  let f (r : ℕ) := 1 / ((r : ℝ) * ((r : ℝ) + 1))
  have hf (r : ℕ) : 0 ≤ f r := by dsimp [f]; positivity
  have hsum : ∑ r ∈ Finset.Ico n N, f r ≤ 1 := by
    change ∑ r ∈ Finset.Ico n N, 1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ 1
    rw [reciprocal_sum n N hn hN, ← one_div]
    exact (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr hn1)
  have hf1 : f n ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hH (r : ℕ) : QH r ≤ (2 * (N : ℝ) ^ 2) * f r := by
    dsimp [QH, f]
    have hd : 0 ≤ (r : ℝ) * ((r : ℝ) + 1) := by positivity
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hd
  have hA (r : ℕ) (hr : 1 ≤ r) : QA r ≤ (6 * (N : ℝ) ^ 2) * f r := by
    dsimp [QA, f]
    rw [mul_one_div]
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have hden : 0 < (r : ℝ) * ((r : ℝ) + 1) := by positivity
    calc
      _ ≤ (6 * (N : ℝ) ^ 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden (by nlinarith)
  have hshift (r : ℕ) (hr : r ∈ Finset.Ico n N) : f (r + 1) ≤ f r := by
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hn.trans (Finset.mem_Ico.mp hr).1
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hKh : QK n ≤ 2 * (N : ℝ) ^ 2 := by
    dsimp [QK]
    exact (div_le_self (by positivity) (by linarith)).trans (by nlinarith)
  have hHx : QH n ≤ 2 * (N : ℝ) ^ 2 :=
    (hH n).trans (mul_le_of_le_one_right (by positivity) hf1)
  have hAy : QA n ≤ 6 * (N : ℝ) ^ 2 :=
    (hA n hn).trans (mul_le_of_le_one_right (by positivity) hf1)
  have hsum_bound (u : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
      (h : ∀ r ∈ Finset.Ico n N, u r ≤ D * f r) :
      (∑ r ∈ Finset.Ico n N, u r * B) / ((n : ℝ) + 1) ≤ D * B := by
    have hs : ∑ r ∈ Finset.Ico n N, u r * B ≤ D * B := calc
      _ ≤ ∑ r ∈ Finset.Ico n N, (D * f r) * B :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (h r hr) hB
      _ = (D * (∑ r ∈ Finset.Ico n N, f r)) * B := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ D * B := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD hsum) hB
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans
      (div_le_self (mul_nonneg hD hB) (by linarith))
  have hzsum := hsum_bound (fun r => 2 * QA (r + 1) + QH r) (14 * (N : ℝ) ^ 2)
    (by positivity) (fun r hr => by
      have ha := (hA (r + 1) (by omega)).trans (mul_le_mul_of_nonneg_left (hshift r hr) (by positivity))
      linarith only [ha, hH r])
  have hwsum := hsum_bound (fun r => 2 * QH r) (4 * (N : ℝ) ^ 2) (by positivity)
    (fun r _ => by linarith only [hH r])
  have hx' := mul_le_mul_of_nonneg_right hHx hB
  have hy' := mul_le_mul_of_nonneg_right hAy hB
  have hk' := mul_le_mul_of_nonneg_right hKh hB
  linarith only [hx, hy, hz, hw, hzsum, hwsum, hx', hy', hk']

theorem one_loop {L : ℕ} {β : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hk₂ : cycleConst 2 = 1) (hk₃ : cycleConst 3 = 1 / 4)
    (hσ : 2 * cycleConst 2 + 3 * spatialConst 4 = 43 / 20)
    (hs₂ : spatialCycleConst 2 1 = 11 / 5)
    (hP : lossP L β = cycleSum L β 2 (markVector [0, 1]))
    (hPfin : lossP L β < ⊤) (hQ : lossQ L β = pathDeficit L β 1)
    (hP₂ : lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]))
    (hP₂fin : lossP2 L β < ⊤)
    (hcycle : |normalizedCycleSum L β 2 (markVector [0, 1]) - cycleConst 2| +
      |spatialCycleCoeff L β 2 1 - spatialCycleConst 2 1| < ε / 8)
    (hthree : |normalizedCycleSum L β 2 (markVector [0, 0, 1]) -
      threeMarkConstDoubled 2| < ε / 8)
    (hpath : |normalizedPathDeficit L β 1 - cycleConst 2| +
      |normalizedMarkedPathDeficit L β 1 0 - cycleConst 3| +
      |normalizedSecondMomentPathDeficit L β 1 - cycleConst 2 - 2 * cycleConst 3| +
      |spatialPathDeficitCoeff L β 1 - (2 * cycleConst 2 + 3 * spatialConst 4)| ≤ ε / 2) :
    let U := cycleUnitU L β 2
    let ζ := zetaReal L β
    lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
        |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| < ε ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| +
        |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε := by
  dsimp only
  rw [normalizedCycleSum_two_marks, ← hP, hk₂, hs₂] at hcycle
  unfold threeMarkConstDoubled at hthree
  simp only [normalizedCycleSum, sum_markVector, List.length_cons, List.length_nil] at hthree
  norm_num at hthree
  rw [← hP₂, hk₂, hk₃] at hthree
  norm_num at hthree
  rw [hσ, hk₂, hk₃, normalizedPathDeficit, ← hQ] at hpath
  change |lossQ L β / cycleUnitU L β 2 - 1| + _ + _ + _ ≤ _ at hpath
  rw [← sub_add_eq_sub_sub, show (1 : ℝ) + 2 * (1 / 4) = 3 / 2 by norm_num] at hpath
  refine ⟨hPfin, hP₂fin, ?_, ?_⟩
  · linarith only [hε, hcycle, hthree, hpath,
      abs_nonneg (spatialCycleCoeff L β 2 1 - 11 / 5),
      abs_nonneg (spatialPathDeficitCoeff L β 1 - 43 / 20)]
  · linarith only [hε, hcycle, hpath,
      abs_nonneg ((lossP L β).toReal / cycleUnitU L β 2 - 1),
      abs_nonneg (lossQ L β / cycleUnitU L β 2 - 1),
      abs_nonneg (normalizedMarkedPathDeficit L β 1 0 - 1 / 4),
      abs_nonneg (normalizedSecondMomentPathDeficit L β 1 - 3 / 2)]

theorem profile_power {r : ℕ} (hr : 2 ≤ r) :
    Integrable (fun p => profilePsi p ^ (r + 2)) omegaMeasure ∧
      (∫ p, profilePsi p ^ (r + 2) ∂omegaMeasure) = cycleConst r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hR : 3 < ((r + 2 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨hi, hI⟩ := continuum_integrals.1 _ hR
  simp only [Real.rpow_natCast] at hi hI
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  have hden : 0 < ((r : ℝ) - 1) := by linarith
  calc
    _ = ((∫ p, profilePsi p ^ (r + 2)) / (2 * Real.pi) ^ 6) / continuumC4 := by
      unfold omegaMeasure
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold continuumC4; positivity),
        smul_eq_mul]
      ring
    _ = _ := by
      rw [hI, continuumC4, cycleConst]
      push_cast
      have hpoly : -(r : ℝ) + (r : ℝ) ^ 3 ≠ 0 := by
        rw [show -(r : ℝ) + (r : ℝ) ^ 3 = ((r : ℝ) - 1) * r * ((r : ℝ) + 1) by ring]
        positivity
      field_simp
      ring_nf
      field_simp [hpoly]
      ring_nf
      have hpoly₂ : -(1 : ℝ) + (r : ℝ) ^ 2 ≠ 0 := by
        have hpos : 0 < -(1 : ℝ) + (r : ℝ) ^ 2 := by nlinarith
        exact hpos.ne'
      field_simp [hpoly₂]
      ring

theorem double_mark_profile {r : ℕ} (hr : 3 ≤ r) :
    (∫ p, profilePsi p ^ (r + 1) * (1 + 2 * profilePsi p) ∂omegaMeasure) =
      cycleConst (r - 1) + 2 * cycleConst r := by
  obtain ⟨h₁, he₁⟩ := profile_power (r := r - 1) (by omega)
  obtain ⟨h₂, he₂⟩ := profile_power (r := r) (by omega)
  rw [show r - 1 + 2 = r + 1 by omega] at h₁ he₁
  have hfun : (fun p => profilePsi p ^ (r + 1) * (1 + 2 * profilePsi p)) =
      fun p => profilePsi p ^ (r + 1) + 2 * profilePsi p ^ (r + 2) := by
    funext p
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
    ring
  rw [hfun, integral_add h₁ (h₂.const_mul 2), integral_const_mul, he₁, he₂]

private theorem cycle_tail {N k : ℕ} (hN : 1 ≤ N) (hk : N + 1 ≤ k) :
    cycleConst k ≤ 6 / (N : ℝ) ^ 3 := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hk' : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hkp : 0 ≤ (k : ℝ) - 1 := by linarith
  have hden : (N : ℝ) ^ 3 ≤ ((k : ℝ) - 1) * k * ((k : ℝ) + 1) := by
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

private theorem spatial_tail {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 2) * spatialConst (N + 3) ≤ 6 / (N : ℝ) ^ 3 := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) ^ 3 ≤ ((N : ℝ) + 1) * ((N : ℝ) + 3) * ((N : ℝ) + 4) := by
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  calc
    _ = 6 / (((N : ℝ) + 1) * ((N : ℝ) + 3) * ((N : ℝ) + 4)) := by
      simp only [spatialConst, Nat.cast_add, Nat.cast_ofNat]
      have h1 : 0 < (N : ℝ) + 3 - 2 := by linarith
      have h2 : 0 < (N : ℝ) + 3 - 1 := by linarith
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- The stationary targets contribute at most eighteen times the inverse cube
of the rank when the four positive path quantities are centered. -/
theorem centered_boundary {N : ℕ} (hN : 1 ≤ N) {x y z w B : ℝ}
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) (hz : z ∈ Set.Icc 0 B)
    (hw : w ∈ Set.Icc 0 B) :
    max (max |x - cycleConst (N + 1)| |y - cycleConst (N + 2)|)
      (max |z - cycleConst (N + 1) - 2 * cycleConst (N + 2)|
        |w - (2 * cycleConst (N + 1) + ((N : ℝ) + 2) * spatialConst (N + 3))|) ≤
      B + 18 / (N : ℝ) ^ 3 := by
  have h₁ := cycle_tail hN (show N + 1 ≤ N + 1 by omega)
  have h₂ := cycle_tail hN (show N + 1 ≤ N + 2 by omega)
  have hσ := spatial_tail hN
  have ha : 0 ≤ cycleConst (N + 1) := by
    have h : 0 ≤ ((N : ℝ) + 1) - 1 := by linarith only [show (0 : ℝ) ≤ N by positivity]
    unfold cycleConst
    push_cast
    positivity
  have hb : 0 ≤ cycleConst (N + 2) := by
    have h : 0 ≤ ((N : ℝ) + 2) - 1 := by linarith only [show (0 : ℝ) ≤ N by positivity]
    unfold cycleConst
    push_cast
    positivity
  have hc : 0 ≤ ((N : ℝ) + 2) * spatialConst (N + 3) := by
    have h₁' : 0 ≤ ((N : ℝ) + 3) - 2 := by linarith only [show (0 : ℝ) ≤ N by positivity]
    have h₂' : 0 ≤ ((N : ℝ) + 3) - 1 := by linarith only [show (0 : ℝ) ≤ N by positivity]
    unfold spatialConst
    push_cast
    positivity
  have herr : 0 ≤ 6 / (N : ℝ) ^ 3 := by positivity
  have hscale : 18 / (N : ℝ) ^ 3 = 3 * (6 / (N : ℝ) ^ 3) := by ring
  rw [hscale]
  simp only [max_le_iff, abs_le]
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  obtain ⟨hz₀, hz₁⟩ := hz
  obtain ⟨hw₀, hw₁⟩ := hw
  exact ⟨⟨⟨by linarith only [hx₀, hx₁, h₁, herr], by linarith only [hx₁, ha, herr]⟩,
    ⟨by linarith only [hy₀, hy₁, h₂, herr], by linarith only [hy₁, hb, herr]⟩⟩,
    ⟨⟨by linarith only [hz₀, hz₁, h₁, h₂], by linarith only [hz₁, ha, hb, herr]⟩,
    ⟨by linarith only [hw₀, hw₁, h₁, hσ], by linarith only [hw₁, ha, hc, herr]⟩⟩⟩

section
open Classical
variable {r : ℕ}
noncomputable section

private abbrev Site := Fin 6 → ℤ
private abbrev T (r : ℕ) := Fin r → Finset Site
private def rooted (x : Site) (A : Finset Site) : ℝ≥0∞ :=
  (A : Set Site).indicator (fun _ => (A.card : ℝ≥0∞)⁻¹) x

private def weight (L : ℕ) (a : Fin r → ℕ) (A : T r) :=
  cycleWeight L (fun i => (A i : Set Site)) * ∏ j, ((A j).card : ℝ≥0∞) ^ a j

private def tr (L : ℕ) (a : Fin r → ℕ) (i j : Fin r) (ω : Bond → Bool) (x y : Site) :=
  ∑' A : T r, if (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A then
    rooted x (A i) * rooted y (A j) * weight L a A else 0

private theorem tr_meas (L : ℕ) (a : Fin r → ℕ) (i j : Fin r) (x y : Site) :
    Measurable fun ω => tr L a i j ω x y := by
  apply Measurable.tsum
  intro A
  apply Measurable.ite _ measurable_const measurable_const
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  change MeasurableSet {ω : Bond → Bool | ∃ v, cluster ω v = (A k : Set Site)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private theorem tr_sum [NeZero r] (L : ℕ) (a : Fin r → ℕ) (i : Fin r)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' y, tr L a 0 i ω 0 y ∂percolationMeasure L β) = cycleSum L β r a := by
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  let f : T r → Fin r → Set Site := fun A k => A k
  let S : Set (T r) := {A | f A ∈ cycleTuples r ω (cluster ω 0)}
  have hf : Function.Injective f := fun _ _ h => funext fun k => Finset.coe_injective (congrFun h k)
  have he : cycleTuples r ω (cluster ω 0) = f '' S := by
    refine Set.Subset.antisymm ?_ (by rintro _ ⟨A, ha, rfl⟩; exact ha)
    intro A hA
    have hh (k : Fin r) : (A k).Finite := by
      obtain ⟨v, hv⟩ := hA.1 k
      rw [← hv]
      exact hω v
    have ha : f (fun k => (hh k).toFinset) = A := by ext; simp [f]
    exact ⟨_, show f _ ∈ cycleTuples r ω (cluster ω 0) from ha.symm ▸ hA, ha⟩
  change _ = (∑' A : cycleTuples r ω (cluster ω 0), cycleWeight L A.val *
    ∏ k, ((A.val k).encard : ℝ≥0∞) ^ a k) / _
  rw [he, tsum_image (fun A => cycleWeight L A * ∏ k, ((A k).encard : ℝ≥0∞) ^ a k) hf.injOn,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_subtype S (fun A => cycleWeight L (f A) *
      (∏ k, ((f A k).encard : ℝ≥0∞) ^ a k) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
  unfold tr
  rw [tsum_comm]
  apply tsum_congr
  intro A
  have hi : Function.Injective (f A) ↔ Function.Injective A := Finset.coe_injective.of_comp_iff A
  have hm : A ∈ S ↔ ((∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A) ∧ 0 ∈ A 0 := by
    constructor
    · rintro ⟨h,h',h0⟩
      exact ⟨⟨h,hi.mp h'⟩, show 0 ∈ f A 0 by rw [h0]; exact mem_cluster_self ω 0⟩
    · rintro ⟨⟨h,h'⟩,h0⟩
      obtain ⟨v,hv⟩ := h 0
      exact ⟨h,hi.mpr h',hv.symm.trans (cluster_eq_of_mem (hv.symm ▸ Finset.mem_coe.mpr h0)).symm⟩
  by_cases hA : (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A
  · obtain ⟨v,hv⟩ := hA.1 i
    have hp : (A i).Nonempty := ⟨v, Finset.mem_coe.mp (hv ▸ mem_cluster_self ω v)⟩
    have hsum : ∑' y, rooted y (A i) = 1 := by
      unfold rooted
      rw [← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe, ENNReal.mul_inv_cancel (by exact_mod_cast hp.card_ne_zero)
          (ENNReal.natCast_ne_top _)]
    simp only [hA, forall_const, and_self, ite_true]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum, mul_one]
    by_cases h0 : 0 ∈ A 0
    · have h := hm.mpr ⟨hA, h0⟩
      have h' : (A 0 : Set Site) = cluster ω 0 := h.2.2
      simp [Set.indicator_of_mem h, rooted, h0, ← h', f, weight, mul_comm]
    · simp [Set.indicator_of_notMem (mt hm.mp (fun h => h0 h.2)), rooted, h0]
  · simp [hA, Set.indicator_of_notMem (mt hm.mp (fun h => hA h.1))]

/-- The positive comparison of the coarse input is rooted at position zero.
Its constant test is the normalized cycle, including all volume marks. -/
private theorem genuine {L : ℕ} {k : ℕ} [NeZero k] {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Fin (2*k) → ℕ) :
    exposureG L β (ContactGraph.cycle k) ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩ a
      (fun _ _ _ _ => 1) = normalizedCycleSum L β (2*k) a := by
  unfold exposureG normalizedCycleSum
  congr 2
  rw [← tr_sum L a 0 β hβ]
  let μ := fun _ : Option (Fin (2*k)) => percolationMeasure L β
  have hp := measurePreserving_eval μ none
  have hm : Measurable (fun ω => ∑' y, tr L a 0 0 ω 0 y) := Measurable.tsum fun y => tr_meas _ _ _ _ _ _
  refine Eq.trans ?_ (hp.lintegral_comp hm)
  apply lintegral_congr
  intro ω
  change _ = ∑' y, tr L a 0 0 (ω none) 0 y
  unfold tr
  rw [tsum_comm]
  apply tsum_congr
  intro A
  erw [Auxiliary164.label_identity L (ContactGraph.cycle k) a (fun _ => ω none) A (fun _ => 1), mul_one]
  change T (2*k) at A
  change @ite ℝ≥0∞ (((∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A) ∧ 0 ∈ A 0)
    (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) (weight L a A / (A 0).card) 0 = _
  by_cases h : (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A
  · by_cases h0 : (0 : Site) ∈ A 0
    · have hp' : (A 0).Nonempty := ⟨0,h0⟩
      have hsum : ∑' y, rooted y (A 0) = 1 := by
        unfold rooted
        rw [← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
          ENat.toENNReal_coe, ENNReal.mul_inv_cancel (by exact_mod_cast hp'.card_ne_zero)
            (ENNReal.natCast_ne_top _)]
      simp only [h, forall_const, and_self, ite_true, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum, mul_one]
      simp [rooted, h0, weight, cycleWeight, div_eq_mul_inv, mul_comm]
    · simp [rooted, h0, h]
  · simp [h]

/-- The genuine exposure at the first position calibrates the two coincident marks. -/
theorem double_mark_from_exposure {L k : ℕ} [NeZero k] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hk : 3 ≤ 2 * k) {err : ℝ}
    (h : |exposureG L β (ContactGraph.cycle k) ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
        (markVector (r := 2 * k) [0, 0]) (fun _ _ _ _ => 1) -
        ∫ p, profilePsi p ^ (2 * k + 1) * (1 + 2 * profilePsi p) ∂omegaMeasure| < err) :
    |normalizedCycleSum L β (2 * k) (markVector (r := 2 * k) [0, 0]) -
      (cycleConst (2 * k - 1) + 2 * cycleConst (2 * k))| < err := by
  rw [genuine hβ, double_mark_profile hk] at h
  exact h

end
end

end Z6.Auxiliary2727
