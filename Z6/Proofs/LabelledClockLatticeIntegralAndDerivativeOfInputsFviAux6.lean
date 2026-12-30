module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux5
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux5
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# The merger source of the labelled clock identity: box to lattice

The raw merger source of the finite-volume identity is a root-anchored functional whose contact
family is the sum over ordered pairs of distinct exterior clusters `A ≠ A'` (inside the box) of
`P(A, A' clusters off F) J_A(b) J_A'(c) W(A, A') ∑_(x' ∈ A, y' ∈ A') f(y' - x')`. Charging each
pair to the cubes of the two cluster sizes dominates both families by `2 𝔼|K_0|³`, and off the
exit of the clusters met by the two contacts the window and lattice indicators agree. So the box
family converges to the lattice family, and the generic root machinery gives the box-to-lattice
limit of the raw merger source.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### The source contact families -/

/-- The free-box source contact family. -/
noncomputable def boxSrcC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site) :
    ℂ :=
  ∑ A ∈ D.powerset, ∑ A' ∈ D.powerset.erase A,
    ((percolationMeasure L β {ω | Auxiliary818.window D ω ∈
        {ω' | (A : Set Site) ∈ clustersOff U ω' ∧ (A' : Set Site) ∈ clustersOff U ω'}}).toReal *
      attachWeight L A b * attachWeight L A' c *
        (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
      ∑ x' ∈ A, ∑ y' ∈ A', f (y' - x')

/-- The lattice source contact family. -/
noncomputable def latSrcC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site) : ℂ :=
  ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
    ((percolationMeasure L β {ω | (A : Set Site) ∈ clustersOff U ω ∧
        (B.val : Set Site) ∈ clustersOff U ω}).toReal *
      attachWeight L A b * attachWeight L B.val c *
        (mergeRate L (A : Set Site) (B.val : Set Site)).toReal : ℝ) *
      ∑ x' ∈ A, ∑ y' ∈ B.val, f (y' - x')

/-- The pair weight `J_A(b) J_B(c) W(A, B)`. -/
noncomputable def srcW (L : ℕ) (A B : Finset Site) (b c : Site) : ℝ :=
  attachWeight L A b * attachWeight L B c * (mergeRate L (A : Set Site) (B : Set Site)).toReal

theorem attachWeight_nonneg (L : ℕ) (A : Finset Site) (b : Site) : 0 ≤ attachWeight L A b :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem srcW_nonneg (L : ℕ) (A B : Finset Site) (b c : Site) : 0 ≤ srcW L A B b c :=
  mul_nonneg (mul_nonneg (attachWeight_nonneg L A b) (attachWeight_nonneg L B c))
    ENNReal.toReal_nonneg

theorem mergeRate_ne_top (L : ℕ) (A B : Finset Site) :
    mergeRate L (A : Set Site) (B : Set Site) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (Auxiliary631.mergeRate_le_encard L A B)

theorem norm_phaseSum_le {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (A B : Finset Site) :
    ‖∑ x' ∈ A, ∑ y' ∈ B, f (y' - x')‖ₑ ≤ (A.card : ℝ≥0∞) * B.card := by
  calc _ ≤ ∑ x' ∈ A, ∑ y' ∈ B, ‖f (y' - x')‖ₑ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => eNorm_sum_le _ _)
    _ ≤ ∑ x' ∈ A, ∑ y' ∈ B, (1 : ℝ≥0∞) := by
        gcongr with x' _ y' _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.mpr (hf _)
    _ = _ := by simp

/-- One summand, in norm: probability times weight times the two cluster sizes. -/
theorem enorm_srcTerm_le {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (p : ℝ≥0∞) (hp : p ≠ ⊤)
    (L : ℕ) (A B : Finset Site) (b c : Site) :
    ‖((p.toReal * attachWeight L A b * attachWeight L B c *
        (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ) : ℂ) *
        ∑ x' ∈ A, ∑ y' ∈ B, f (y' - x')‖ₑ ≤
      p * (ENNReal.ofReal (srcW L A B b c) * ((A.card : ℝ≥0∞) * B.card)) := by
  rw [eNorm_mul]
  have h1 : ‖(((p.toReal * attachWeight L A b * attachWeight L B c *
      (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ)) : ℂ)‖ₑ =
      p * ENNReal.ofReal (srcW L A B b c) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_assoc, mul_assoc,
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (by
        simpa [srcW, mul_assoc] using srcW_nonneg L A B b c)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp, srcW, mul_assoc]
  rw [h1, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (norm_phaseSum_le hf A B) _) _

/-! ### Charging a pair of clusters to the cubes of their sizes -/

open Classical in
/-- The row charge of the exterior cluster `A` at the contact `b`. -/
noncomputable def srcRow (L : ℕ) (U : Finset Site) (b : Site) (A : Finset Site)
    (η : Bond → Bool) : ℝ≥0∞ :=
  if (A : Set Site) ∈ clustersOff U η then ENNReal.ofReal (attachWeight L A b) else 0

theorem srcRow_J (L : ℕ) (b : Site) :
    ∑' x, ENNReal.ofReal (interaction L (b - x)) ≤ 1 := by
  refine (tsum_comp_le_tsum_of_injective (f := fun x : Site => b - x)
    (by intro x y h; exact sub_right_injective h)
    (fun z => ENNReal.ofReal (interaction L z))).trans (Auxiliary631.tsum_ofReal_interaction_le_one L)

theorem srcRow_bound (L : ℕ) (U : Finset Site) (b : Site) (η : Bond → Bool) (k : ℕ) :
    ∑' A : Finset Site, srcRow L U b A η * A.card ^ k ≤
      ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((clusterOff U η x).encard : ℝ≥0∞) ^ k := by
  classical
  let t (A : Finset Site) (x : Site) : ℝ≥0∞ :=
    if x ∈ A ∧ (A : Set Site) ∈ clustersOff U η then
      ENNReal.ofReal (interaction L (b - x)) * (A.card : ℝ≥0∞) ^ k else 0
  have hA (A : Finset Site) : srcRow L U b A η * A.card ^ k = ∑' x, t A x := by
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [t, hx])]
    by_cases ha : (A : Set Site) ∈ clustersOff U η
    · rw [srcRow, ite_eq_left ha, attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun x _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by simp [t, hx, ha]
    · simp [srcRow, ha, t]
  simp_rw [hA]
  rw [tsum_comm]
  refine tsum_le_tsum fun x => ?_
  by_cases h : ∃ A : Finset Site, x ∈ A ∧ (A : Set Site) ∈ clustersOff U η
  · obtain ⟨A, hx, ha⟩ := h
    have he := (Auxiliary93.mem_shape_event hx).mp ha
    rw [tsum_eq_single A]
    · simp [t, hx, ha, he]
    · intro B hB
      exact ite_eq_right fun h => hB (Finset.coe_injective
        (((Auxiliary93.mem_shape_event h.1).mp h.2).symm.trans he))
  · simp [t, not_exists.mp h]

theorem srcRow_one (L : ℕ) (U : Finset Site) (b : Site) (η : Bond → Bool) :
    ∑' A, srcRow L U b A η ≤ 1 := by
  simpa using (srcRow_bound L U b η 0).trans (by simpa using srcRow_J L b :
    ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((clusterOff U η x).encard : ℝ≥0∞) ^ 0 ≤ 1)

open Classical in
/-- The summed pair charge of a configuration. -/
noncomputable def srcPairW (L : ℕ) (U : Finset Site) (b c : Site) (η : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
    if (A : Set Site) ∈ clustersOff U η ∧ (B.val : Set Site) ∈ clustersOff U η then
      ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card) else 0

/-- The cube sum `∑_x J(b - x) |K_x^U|³`. -/
noncomputable def srcCube (L : ℕ) (U : Finset Site) (b : Site) (η : Bond → Bool) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((clusterOff U η x).encard : ℝ≥0∞) ^ 3

/-- **Pair charge.** `W(A,B) |A| |B| ≤ |A|³ + |B|³` and one contact per cluster. -/
theorem srcPairW_le (L : ℕ) (U : Finset Site) (b c : Site) (η : Bond → Bool) :
    srcPairW L U b c η ≤ srcCube L U b η + srcCube L U c η := by
  classical
  have hpt (A B : Finset Site) :
      (if (A : Set Site) ∈ clustersOff U η ∧ (B : Set Site) ∈ clustersOff U η then
        ENNReal.ofReal (srcW L A B b c) * ((A.card : ℝ≥0∞) * B.card) else 0) ≤
        srcRow L U b A η * A.card ^ 3 * srcRow L U c B η +
          srcRow L U b A η * (srcRow L U c B η * B.card ^ 3) := by
    split_ifs with h
    · have hr : mergeRate L (A : Set Site) (B : Set Site) ≤ A.card := by
        simpa using Auxiliary631.mergeRate_le_encard L A B
      have hc : mergeRate L (A : Set Site) (B : Set Site) * (A.card * (B.card : ℝ≥0∞)) ≤
          (A.card : ℝ≥0∞) ^ 3 + (B.card : ℝ≥0∞) ^ 3 := by
        rcases le_total (A.card : ℝ≥0∞) (B.card : ℝ≥0∞) with hab | hab
        · refine le_add_left (b := (A.card : ℝ≥0∞) ^ 3) ?_
          rw [pow_succ', sq]
          exact mul_le_mul' (hr.trans hab) (mul_le_mul_left hab _)
        · refine le_add_right ?_
          rw [pow_succ', sq]
          exact mul_le_mul' hr (mul_le_mul_right hab _)
      simp only [srcRow, h.1, h.2, ↓reduceIte, srcW]
      rw [ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg L A b)
        (attachWeight_nonneg L B c)), ENNReal.ofReal_mul (attachWeight_nonneg L A b),
        ENNReal.ofReal_toReal (mergeRate_ne_top L A B)]
      calc _ = ENNReal.ofReal (attachWeight L A b) * ENNReal.ofReal (attachWeight L B c) *
            (mergeRate L (A : Set Site) (B : Set Site) * (A.card * (B.card : ℝ≥0∞))) := by
            ring
        _ ≤ ENNReal.ofReal (attachWeight L A b) * ENNReal.ofReal (attachWeight L B c) *
            ((A.card : ℝ≥0∞) ^ 3 + (B.card : ℝ≥0∞) ^ 3) := mul_le_mul_right hc _
        _ = _ := by ring
    · exact bot_le
  calc srcPairW L U b c η
      ≤ ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
          (srcRow L U b A η * A.card ^ 3 * srcRow L U c B.val η +
            srcRow L U b A η * (srcRow L U c B.val η * B.val.card ^ 3)) :=
        tsum_le_tsum fun A => tsum_le_tsum fun B => hpt A B.val
    _ ≤ ∑' A : Finset Site, ∑' B : Finset Site,
          (srcRow L U b A η * A.card ^ 3 * srcRow L U c B η +
            srcRow L U b A η * (srcRow L U c B η * B.card ^ 3)) :=
        tsum_le_tsum fun A => tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun B => srcRow L U b A η * A.card ^ 3 * srcRow L U c B η +
            srcRow L U b A η * (srcRow L U c B η * B.card ^ 3))
    _ ≤ (∑' A, srcRow L U b A η * A.card ^ 3) + ∑' B, srcRow L U c B η * B.card ^ 3 := by
        simp only [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        exact add_le_add ((mul_le_mul_right (srcRow_one L U c η) _).trans_eq (mul_one _))
          ((mul_le_mul_left (srcRow_one L U b η) _).trans_eq (one_mul _))
    _ ≤ _ := add_le_add (srcRow_bound L U b η 3) (srcRow_bound L U c η 3)

/-! ### Cube sums of the lattice clusters -/

/-- The cube sum of the lattice clusters, `∑_x J(b - x) |K_x|³`. -/
noncomputable def cubeAll (L : ℕ) (b : Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((cluster ω x).encard : ℝ≥0∞) ^ 3

theorem measurable_cubeAll (L : ℕ) (b : Site) : Measurable (cubeAll L b) :=
  Measurable.tsum fun x => ((measurable_encard_cluster x).pow_const 3).const_mul _

theorem srcCube_le_cubeAll (L : ℕ) (U : Finset Site) (b : Site) {η ω : Bond → Bool}
    (h : ∀ x, clusterOff U η x ⊆ cluster ω x) : srcCube L U b η ≤ cubeAll L b ω :=
  tsum_le_tsum fun x => mul_le_mul_right (pow_le_pow_left₀ bot_le
    (ENat.toENNReal_le.2 (Set.encard_le_encard (h x))) 3) _

theorem cube_le_quartic {a M : ℝ≥0∞} (hM0 : M ≠ 0) (hMt : M ≠ ⊤) :
    a ^ 3 ≤ a ^ 4 / M + M ^ 3 := by
  by_cases h : a ≤ M
  · exact le_add_left (pow_le_pow_left₀ bot_le h 3)
  · refine le_add_right ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMt)]
    calc a ^ 3 * M ≤ a ^ 3 * a := mul_le_mul_right (le_of_lt (lt_of_not_ge h)) _
      _ = a ^ 4 := (pow_succ a 3).symm

/-- The fourth moment `𝔼|K_0|⁴` at `β₂`. -/
noncomputable def quartic (L : ℕ) (β₂ : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 4 ∂percolationMeasure L β₂

/-- The third moment `𝔼|K_0|³` at `β₂`. -/
noncomputable def cubic (L : ℕ) (β₂ : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 ∂percolationMeasure L β₂

theorem lintegral_pow_le (L : ℕ) {β β₂ : ℝ≥0} (hβ : β ≤ β₂) (x : Site) (k : ℕ) :
    ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β ≤
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β₂ := by
  rw [lintegral_encard_pow_translate]
  exact lintegral_cluster_mono L hβ (Bridge.measurable_coe_encard.pow_const k)
    fun K K' h => pow_le_pow_left₀ bot_le (ENat.toENNReal_le.2 (Set.encard_le_encard h)) k

/-- On an event `E`, the cube sum costs `𝔼|K_0|⁴/M + M³ P(E)`. -/
theorem setLIntegral_cubeAll_le (L : ℕ) {β β₂ : ℝ≥0} (hβ : β ≤ β₂) (b : Site)
    (E : Set (Bond → Bool)) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMt : M ≠ ⊤) :
    ∫⁻ ω in E, cubeAll L b ω ∂percolationMeasure L β ≤
      quartic L β₂ / M + M ^ 3 * percolationMeasure L β E := by
  have hx (x : Site) : ∫⁻ ω in E, ((cluster ω x).encard : ℝ≥0∞) ^ 3 ∂percolationMeasure L β ≤
      quartic L β₂ / M + M ^ 3 * percolationMeasure L β E := by
    calc _ ≤ ∫⁻ ω in E, (((cluster ω x).encard : ℝ≥0∞) ^ 4 * M⁻¹ + M ^ 3)
          ∂percolationMeasure L β :=
          lintegral_mono fun ω => by
            rw [← div_eq_mul_inv]
            exact cube_le_quartic hM0 hMt
      _ = (∫⁻ ω in E, ((cluster ω x).encard : ℝ≥0∞) ^ 4 ∂percolationMeasure L β) * M⁻¹ +
            M ^ 3 * percolationMeasure L β E := by
          rw [lintegral_add_right _ measurable_const, lintegral_mul_const _
            ((measurable_encard_cluster x).pow_const 4), setLIntegral_const]
      _ ≤ _ := by
          rw [div_eq_mul_inv]
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans (lintegral_pow_le L hβ x 4)
  simp only [cubeAll]
  rw [lintegral_tsum fun x =>
    (((measurable_encard_cluster x).pow_const 3).const_mul _).aemeasurable]
  calc _ ≤ ∑' x, ENNReal.ofReal (interaction L (b - x)) *
        (quartic L β₂ / M + M ^ 3 * percolationMeasure L β E) :=
        tsum_le_tsum fun x => by
          rw [lintegral_const_mul _ ((measurable_encard_cluster x).pow_const 3)]
          exact mul_le_mul_right (hx x) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact (mul_le_mul_left (srcRow_J L b) _).trans_eq (one_mul _)

theorem lintegral_cubeAll_le (L : ℕ) {β β₂ : ℝ≥0} (hβ : β ≤ β₂) (b : Site) :
    ∫⁻ ω, cubeAll L b ω ∂percolationMeasure L β ≤ cubic L β₂ := by
  simp only [cubeAll]
  rw [lintegral_tsum fun x =>
    (((measurable_encard_cluster x).pow_const 3).const_mul _).aemeasurable]
  calc _ ≤ ∑' x, ENNReal.ofReal (interaction L (b - x)) * cubic L β₂ :=
        tsum_le_tsum fun x => by
          rw [lintegral_const_mul _ ((measurable_encard_cluster x).pow_const 3)]
          exact mul_le_mul_right (lintegral_pow_le L hβ x 3) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact (mul_le_mul_left (srcRow_J L b) _).trans_eq (one_mul _)

/-! ### Double sums -/

theorem enorm_tsum2_le {ι : Type*} {κ : ι → Type*} (u : (i : ι) → κ i → ℂ) :
    ‖∑' i, ∑' j, u i j‖ₑ ≤ ∑' i, ∑' j, ‖u i j‖ₑ :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun _ => eNorm_tsum_le_tsum_eNorm)

theorem tsum2_sub {ι : Type*} {κ : ι → Type*} (u v : (i : ι) → κ i → ℂ)
    (hu : ∑' i, ∑' j, ‖u i j‖ₑ ≠ ⊤) (hv : ∑' i, ∑' j, ‖v i j‖ₑ ≠ ⊤) :
    ∑' i, ∑' j, u i j - ∑' i, ∑' j, v i j = ∑' i, ∑' j, (u i j - v i j) := by
  have hs (w : (i : ι) → κ i → ℂ) (hw : ∑' i, ∑' j, ‖w i j‖ₑ ≠ ⊤) :
      (∀ i, Summable (w i)) ∧ Summable fun i => ∑' j, w i j :=
    ⟨fun i => summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top hw
      (le_tsum (fun i => ∑' j, ‖w i j‖ₑ) i)),
     summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top hw
      (tsum_le_tsum fun _ => eNorm_tsum_le_tsum_eNorm))⟩
  obtain ⟨su, sU⟩ := hs u hu
  obtain ⟨sv, sV⟩ := hs v hv
  rw [← sU.tsum_sub sV]
  exact tsum_congr fun i => ((su i).tsum_sub (sv i)).symm

/-- A double family supported in the subsets of `D` is the finite powerset sum. -/
theorem sum_powerset_eq_tsum (D : Finset Site) (g : Finset Site → Finset Site → ℂ) :
    ∑ A ∈ D.powerset, ∑ A' ∈ D.powerset.erase A, g A A' =
      ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
        (if A ⊆ D ∧ B.val ⊆ D then g A B.val else 0) := by
  classical
  symm
  rw [tsum_eq_sum (s := D.powerset) fun A hA => by
    rw [Finset.mem_powerset] at hA
    simp [hA]]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mem_powerset] at hA
  have h1 := tsum_subtype ({B | B ≠ A} : Set (Finset Site))
    (fun B => if A ⊆ D ∧ B ⊆ D then g A B else 0)
  refine h1.trans ?_
  rw [tsum_eq_sum (s := D.powerset.erase A) fun B hB => ?_]
  · refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hne, hBD⟩ := Finset.mem_erase.mp hB
    rw [Set.indicator_of_mem (show B ∈ ({B | B ≠ A} : Set (Finset Site)) from hne),
      ite_eq_left ⟨hA, Finset.mem_powerset.mp hBD⟩]
  · by_cases hne : B = A
    · exact Set.indicator_of_notMem (by simpa using hne) _
    · have : ¬ B ⊆ D := fun h => hB (Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr h⟩)
      simp [this]

/-! ### Window events of a pair of exterior clusters -/

/-- The window event: both clusters lie in the box and are clusters off `U` of the window. -/
def srcS (D U A B : Finset Site) : Set (Bond → Bool) :=
  {ω | A ⊆ D ∧ B ⊆ D ∧ (A : Set Site) ∈ clustersOff U (Auxiliary818.window D ω) ∧
    (B : Set Site) ∈ clustersOff U (Auxiliary818.window D ω)}

/-- The lattice event: both sets are clusters off `U`. -/
def srcT (U A B : Finset Site) : Set (Bond → Bool) :=
  {ω | (A : Set Site) ∈ clustersOff U ω ∧ (B : Set Site) ∈ clustersOff U ω}

theorem measurableSet_srcT (U A B : Finset Site) : MeasurableSet (srcT U A B) :=
  (Auxiliary45.measurableSet_mem_clustersOff U A).inter (Auxiliary45.measurableSet_mem_clustersOff U B)

theorem measurableSet_srcS (D U A B : Finset Site) : MeasurableSet (srcS D U A B) := by
  by_cases h : A ⊆ D ∧ B ⊆ D
  · have : srcS D U A B = Auxiliary818.window D ⁻¹' srcT U A B := by
      ext ω
      simp [srcS, srcT, h.1, h.2]
    rw [this]
    exact Auxiliary818.window_measurable D (measurableSet_srcT U A B)
  · have : srcS D U A B = ∅ := by
      ext ω
      simp only [srcS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    rw [this]
    exact MeasurableSet.empty

/-- One summand of a source contact family at the pair probability `p`. -/
noncomputable def srcTerm (L : ℕ) (f : Site → ℂ) (b c : Site) (p : ℝ≥0∞) (A B : Finset Site) :
    ℂ :=
  ((p.toReal * attachWeight L A b * attachWeight L B c *
      (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ) : ℂ) *
    ∑ x' ∈ A, ∑ y' ∈ B, f (y' - x')

theorem boxSrcC_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site) :
    boxSrcC L β f D U b c = ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
      srcTerm L f b c (percolationMeasure L β (srcS D U A B.val)) A B.val := by
  rw [boxSrcC, sum_powerset_eq_tsum]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  by_cases h : A ⊆ D ∧ B.val ⊆ D
  · have hs : srcS D U A B.val = {ω | Auxiliary818.window D ω ∈ {ω' | (A : Set Site) ∈ clustersOff U ω' ∧
        (B.val : Set Site) ∈ clustersOff U ω'}} := by
      ext ω
      simp [srcS, h.1, h.2]
    rw [ite_eq_left h, srcTerm, hs]
  · rw [ite_eq_right h]
    have : srcS D U A B.val = ∅ := by
      ext ω
      simp only [srcS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    simp [srcTerm, this]

theorem latSrcC_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site) :
    latSrcC L β f U b c = ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
      srcTerm L f b c (percolationMeasure L β (srcT U A B.val)) A B.val := by
  unfold latSrcC srcTerm srcT
  rfl

theorem enorm_srcTermR_le {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (r : ℝ) (L : ℕ)
    (A B : Finset Site) (b c : Site) :
    ‖((r * attachWeight L A b * attachWeight L B c *
        (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ) : ℂ) *
        ∑ x' ∈ A, ∑ y' ∈ B, f (y' - x')‖ₑ ≤
      ENNReal.ofReal |r| * (ENNReal.ofReal (srcW L A B b c) * ((A.card : ℝ≥0∞) * B.card)) := by
  rw [eNorm_mul]
  have h1 : ‖(((r * attachWeight L A b * attachWeight L B c *
      (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ)) : ℂ)‖ₑ =
      ENNReal.ofReal |r| * ENNReal.ofReal (srcW L A B b c) := by
    rw [show r * attachWeight L A b * attachWeight L B c *
        (mergeRate L (A : Set Site) (B : Set Site)).toReal = r * srcW L A B b c by
          simp only [srcW]; ring,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (srcW_nonneg L A B b c), ENNReal.ofReal_mul (abs_nonneg r)]
  rw [h1, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (norm_phaseSum_le hf A B) _) _

theorem enorm_srcTerm_sub_le {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (L : ℕ) (b c : Site)
    (p q : ℝ≥0∞) (A B : Finset Site) :
    ‖srcTerm L f b c p A B - srcTerm L f b c q A B‖ₑ ≤
      ENNReal.ofReal |p.toReal - q.toReal| *
        (ENNReal.ofReal (srcW L A B b c) * ((A.card : ℝ≥0∞) * B.card)) := by
  have h : srcTerm L f b c p A B - srcTerm L f b c q A B =
      (((p.toReal - q.toReal) * attachWeight L A b * attachWeight L B c *
        (mergeRate L (A : Set Site) (B : Set Site)).toReal : ℝ) : ℂ) *
        ∑ x' ∈ A, ∑ y' ∈ B, f (y' - x') := by
    simp only [srcTerm]
    push_cast
    ring
  rw [h]
  exact enorm_srcTermR_le hf _ L A B b c

theorem ofReal_abs_measure_sub_le {μ : Measure (Bond → Bool)} [IsProbabilityMeasure μ]
    (S T : Set (Bond → Bool)) :
    ENNReal.ofReal |(μ S).toReal - (μ T).toReal| ≤ μ (S \ T) + μ (T \ S) := by
  have h1 : (μ S).toReal ≤ (μ (S \ T)).toReal + (μ T).toReal :=
    toReal_measure_le_add fun ω h => by by_cases hT : ω ∈ T <;> simp [h, hT]
  have h2 : (μ T).toReal ≤ (μ (T \ S)).toReal + (μ S).toReal :=
    toReal_measure_le_add fun ω h => by by_cases hS : ω ∈ S <;> simp [h, hS]
  rcases le_total (μ T).toReal (μ S).toReal with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (ENNReal.ofReal_le_ofReal (show _ ≤ (μ (S \ T)).toReal by linarith)).trans ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact le_self_add
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine (ENNReal.ofReal_le_ofReal (show _ ≤ (μ (T \ S)).toReal by linarith)).trans ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact le_add_self

/-! ### Window and lattice events agree off the exit of the contact clusters -/

/-- Off the exit of the cluster of a site `a ∈ A`, the window sees `A` as a cluster off `U`
exactly when the lattice does. -/
theorem window_clustersOff_iff {D U A : Finset Site} {a : Site} (ha : a ∈ A) {R : ℕ}
    (hR : supBall a R ⊆ D) {ω : Bond → Bool} (hω : ω ∉ exitSet a R) :
    (A ⊆ D ∧ (A : Set Site) ∈ clustersOff U (Auxiliary818.window D ω)) ↔
      (A : Set Site) ∈ clustersOff U ω := by
  have hC : cluster ω a ⊆ (D : Set Site) :=
    (cluster_subset_supBall hω).trans (by exact_mod_cast hR)
  rw [Auxiliary93.mem_shape_event ha, Auxiliary93.mem_shape_event ha, clusterOff_window_eq D U ω a hC]
  refine ⟨And.right, fun h => ⟨fun z hz => ?_, h⟩⟩
  have hz' : z ∈ clusterOff U ω a := by rw [h]; exact_mod_cast hz
  exact_mod_cast hC (Auxiliary47.clusterOff_subset_cluster U ω a hz')

theorem exists_mem_supBall_of_attachWeight_ne_zero {L : ℕ} {A : Finset Site} {b : Site}
    (h : attachWeight L A b ≠ 0) : ∃ a ∈ A, a ∈ supBall b L := by
  by_contra hc
  apply h
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [show b - a = -(a - b) by abel, Bridge.interaction_neg]
  exact interaction_eq_zero_of_notMem_supBall L (fun h' => hc ⟨a, ha, h'⟩)

/-- The bad event: some cluster of a site of `W` leaves its sup-ball of radius `R`. -/
def srcBad (W : Finset Site) (R : ℕ) : Set (Bond → Bool) := {ω | ∃ z ∈ W, ω ∈ exitSet z R}

theorem measurableSet_srcBad (W : Finset Site) (R : ℕ) : MeasurableSet (srcBad W R) := by
  have : srcBad W R = ⋃ z ∈ W, exitSet z R := by
    ext ω
    simp [srcBad]
  rw [this]
  exact Finset.measurableSet_biUnion W fun z _ => measurableSet_exitSet z R

theorem srcS_iff_srcT {L : ℕ} {D U A B W : Finset Site} {b c : Site} {R : ℕ}
    (hW : supBall b L ∪ supBall c L ⊆ W) (hD : ∀ z ∈ W, supBall z R ⊆ D)
    (hw : srcW L A B b c ≠ 0) {ω : Bond → Bool} (hω : ω ∉ srcBad W R) :
    ω ∈ srcS D U A B ↔ ω ∈ srcT U A B := by
  have hA : attachWeight L A b ≠ 0 := fun h => hw (by simp [srcW, h])
  have hB : attachWeight L B c ≠ 0 := fun h => hw (by simp [srcW, h])
  obtain ⟨a, ha, hab⟩ := exists_mem_supBall_of_attachWeight_ne_zero hA
  obtain ⟨a', ha', hac⟩ := exists_mem_supBall_of_attachWeight_ne_zero hB
  have hzW : a ∈ W := hW (Finset.mem_union_left _ hab)
  have hzW' : a' ∈ W := hW (Finset.mem_union_right _ hac)
  have he : ω ∉ exitSet a R := fun h => hω ⟨a, hzW, h⟩
  have he' : ω ∉ exitSet a' R := fun h => hω ⟨a', hzW', h⟩
  have h1 := window_clustersOff_iff (U := U) ha (hD a hzW) he
  have h2 := window_clustersOff_iff (U := U) ha' (hD a' hzW') he'
  simp only [srcS, srcT, Set.mem_ofPred_eq]
  rw [← h1, ← h2]
  tauto

/-! ### Summing the events against the pair charge -/

theorem tsum2_measure_le {ν : Measure (Bond → Bool)}
    (S : (A : Finset Site) → {B : Finset Site // B ≠ A} → Set (Bond → Bool))
    (hS : ∀ A B, MeasurableSet (S A B))
    (w : (A : Finset Site) → {B : Finset Site // B ≠ A} → ℝ≥0∞) (G : (Bond → Bool) → ℝ≥0∞)
    (hG : ∀ ω, ∑' A, ∑' B, (S A B).indicator (fun _ => w A B) ω ≤ G ω) :
    ∑' A, ∑' B, ν (S A B) * w A B ≤ ∫⁻ ω, G ω ∂ν := by
  have h (A : Finset Site) (B : {B : Finset Site // B ≠ A}) :
      ν (S A B) * w A B = ∫⁻ ω, (S A B).indicator (fun _ => w A B) ω ∂ν := by
    rw [lintegral_indicator_const (hS A B), mul_comm]
  simp_rw [h]
  calc _ = ∑' A, ∫⁻ ω, ∑' B, (S A B).indicator (fun _ => w A B) ω ∂ν :=
        tsum_congr fun A => (lintegral_tsum fun B =>
          (measurable_const.indicator (hS A B)).aemeasurable).symm
    _ = ∫⁻ ω, ∑' A, ∑' B, (S A B).indicator (fun _ => w A B) ω ∂ν :=
        (lintegral_tsum fun A => (Measurable.tsum fun B =>
          measurable_const.indicator (hS A B)).aemeasurable).symm
    _ ≤ _ := lintegral_mono hG

/-! ### Bounds and convergence of the source contact families -/

theorem pairW_window_le (L : ℕ) (D U : Finset Site) (b c : Site) (ω : Bond → Bool) :
    srcPairW L U b c (Auxiliary818.window D ω) ≤ cubeAll L b ω + cubeAll L c ω :=
  (srcPairW_le L U b c _).trans (add_le_add
    (srcCube_le_cubeAll L U b fun x => clusterOff_thin_subset (Auxiliary818.window_le D) U ω x)
    (srcCube_le_cubeAll L U c fun x => clusterOff_thin_subset (Auxiliary818.window_le D) U ω x))

theorem pairW_lat_le (L : ℕ) (U : Finset Site) (b c : Site) (ω : Bond → Bool) :
    srcPairW L U b c ω ≤ cubeAll L b ω + cubeAll L c ω :=
  (srcPairW_le L U b c _).trans (add_le_add
    (srcCube_le_cubeAll L U b fun x => Auxiliary47.clusterOff_subset_cluster U ω x)
    (srcCube_le_cubeAll L U c fun x => Auxiliary47.clusterOff_subset_cluster U ω x))

theorem indicator_srcS_le (L : ℕ) (D U : Finset Site) (b c : Site) (ω : Bond → Bool) :
    ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A}, (srcS D U A B.val).indicator
      (fun _ => ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card)) ω ≤
      srcPairW L U b c (Auxiliary818.window D ω) := by
  unfold srcPairW
  refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
  by_cases h : ω ∈ srcS D U A B.val
  · rw [Set.indicator_of_mem h, ite_eq_left ⟨h.2.2.1, h.2.2.2⟩]
  · rw [Set.indicator_of_notMem h]
    exact bot_le

theorem indicator_srcT_le (L : ℕ) (U : Finset Site) (b c : Site) (ω : Bond → Bool) :
    ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A}, (srcT U A B.val).indicator
      (fun _ => ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card)) ω ≤
      srcPairW L U b c ω := by
  unfold srcPairW
  refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
  by_cases h : ω ∈ srcT U A B.val
  · rw [Set.indicator_of_mem h, ite_eq_left (show (A : Set Site) ∈ clustersOff U ω ∧
      (B.val : Set Site) ∈ clustersOff U ω from h)]
  · rw [Set.indicator_of_notMem h]
    exact bot_le

theorem lintegral_cube2_le (L : ℕ) {β β₂ : ℝ≥0} (hβ : β ≤ β₂) (b c : Site) :
    ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂percolationMeasure L β ≤ 2 * cubic L β₂ := by
  rw [lintegral_add_left (measurable_cubeAll L b), two_mul]
  exact add_le_add (lintegral_cubeAll_le L hβ b) (lintegral_cubeAll_le L hβ c)

theorem cubic_ne_top {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) :
    cubic L β₂ ≠ ⊤ :=
  (lintegral_encard_pow_lt_top hβ₂ 3).ne

theorem enorm_srcTerm_le' {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (L : ℕ) (b c : Site) (p : ℝ≥0∞)
    (hp : p ≠ ⊤) (A B : Finset Site) :
    ‖srcTerm L f b c p A B‖ₑ ≤
      p * (ENNReal.ofReal (srcW L A B b c) * ((A.card : ℝ≥0∞) * B.card)) := by
  unfold srcTerm
  exact enorm_srcTerm_le hf p hp L A B b c

section estimates

variable {L : ℕ} {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
include hf

theorem tsum_enorm_box_le (β : ℝ≥0) (D U : Finset Site) (b c : Site) :
    ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
      ‖srcTerm L f b c (percolationMeasure L β (srcS D U A B.val)) A B.val‖ₑ ≤
      ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂percolationMeasure L β := by
  have h1 : ∀ (A : Finset Site) (B : {B : Finset Site // B ≠ A}),
      ‖srcTerm L f b c (percolationMeasure L β (srcS D U A B.val)) A B.val‖ₑ ≤
        percolationMeasure L β (srcS D U A B.val) *
          (ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card)) :=
    fun A B => enorm_srcTerm_le' hf L b c _ (measure_ne_top _ _) A B.val
  have h2 := tsum2_measure_le (ν := percolationMeasure L β) (fun A B => srcS D U A B.val)
    (fun A B => measurableSet_srcS D U A B.val)
    (fun A B => ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card))
    (fun ω => srcPairW L U b c (Auxiliary818.window D ω)) (indicator_srcS_le L D U b c)
  calc _ ≤ _ := tsum_le_tsum fun A => tsum_le_tsum fun B => h1 A B
    _ ≤ _ := h2
    _ ≤ _ := lintegral_mono fun ω => pairW_window_le L D U b c ω

theorem tsum_enorm_lat_le (β : ℝ≥0) (U : Finset Site) (b c : Site) :
    ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
      ‖srcTerm L f b c (percolationMeasure L β (srcT U A B.val)) A B.val‖ₑ ≤
      ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂percolationMeasure L β := by
  have h1 : ∀ (A : Finset Site) (B : {B : Finset Site // B ≠ A}),
      ‖srcTerm L f b c (percolationMeasure L β (srcT U A B.val)) A B.val‖ₑ ≤
        percolationMeasure L β (srcT U A B.val) *
          (ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card)) :=
    fun A B => enorm_srcTerm_le' hf L b c _ (measure_ne_top _ _) A B.val
  have h2 := tsum2_measure_le (ν := percolationMeasure L β) (fun A B => srcT U A B.val)
    (fun A B => measurableSet_srcT U A B.val)
    (fun A B => ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card))
    (fun ω => srcPairW L U b c ω) (indicator_srcT_le L U b c)
  calc _ ≤ _ := tsum_le_tsum fun A => tsum_le_tsum fun B => h1 A B
    _ ≤ _ := h2
    _ ≤ _ := lintegral_mono fun ω => pairW_lat_le L U b c ω

theorem norm_boxSrcC_le {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0}
    (hβ : β ≤ β₂) (D U : Finset Site) (b c : Site) :
    ‖boxSrcC L β f D U b c‖ ≤ (2 * cubic L β₂).toReal := by
  refine norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top (by norm_num) (cubic_ne_top hβ₂)) ?_
  rw [boxSrcC_eq]
  exact (enorm_tsum2_le _).trans ((tsum_enorm_box_le hf β D U b c).trans
    (lintegral_cube2_le L hβ b c))

theorem norm_latSrcC_le {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0}
    (hβ : β ≤ β₂) (U : Finset Site) (b c : Site) :
    ‖latSrcC L β f U b c‖ ≤ (2 * cubic L β₂).toReal := by
  refine norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top (by norm_num) (cubic_ne_top hβ₂)) ?_
  rw [latSrcC_eq]
  exact (enorm_tsum2_le _).trans ((tsum_enorm_lat_le hf β U b c).trans
    (lintegral_cube2_le L hβ b c))

/-- **The window and lattice source families differ by the cube sums on the bad event.** -/
theorem enorm_boxSrcC_sub_le {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0}
    (hβ : β ≤ β₂) (D U W : Finset Site) (b c : Site) (R : ℕ)
    (hW : supBall b L ∪ supBall c L ⊆ W) (hD : ∀ z ∈ W, supBall z R ⊆ D) :
    ‖boxSrcC L β f D U b c - latSrcC L β f U b c‖ₑ ≤
      2 * ∫⁻ ω in srcBad W R, (cubeAll L b ω + cubeAll L c ω) ∂percolationMeasure L β := by
  set μ := percolationMeasure L β
  set ν := μ.restrict (srcBad W R)
  have hfin : ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (cubic_ne_top hβ₂))
      (lintegral_cube2_le L hβ b c)
  rw [boxSrcC_eq, latSrcC_eq, tsum2_sub _ _ (ne_top_of_le_ne_top hfin
    (tsum_enorm_box_le hf β D U b c)) (ne_top_of_le_ne_top hfin (tsum_enorm_lat_le hf β U b c))]
  refine (enorm_tsum2_le _).trans ?_
  set Wt := fun (A : Finset Site) (B : {B : Finset Site // B ≠ A}) =>
    ENNReal.ofReal (srcW L A B.val b c) * ((A.card : ℝ≥0∞) * B.val.card)
  have hterm (A : Finset Site) (B : {B : Finset Site // B ≠ A}) :
      ‖srcTerm L f b c (μ (srcS D U A B.val)) A B.val -
        srcTerm L f b c (μ (srcT U A B.val)) A B.val‖ₑ ≤
        ν (srcS D U A B.val) * Wt A B + ν (srcT U A B.val) * Wt A B := by
    refine (enorm_srcTerm_sub_le hf L b c _ _ A B.val).trans ?_
    by_cases hw : srcW L A B.val b c = 0
    · simp [hw]
    · rw [← add_mul]
      refine mul_le_mul_left ((ofReal_abs_measure_sub_le _ _).trans (add_le_add ?_ ?_)) _
      · rw [Measure.restrict_apply (measurableSet_srcS D U A B.val)]
        refine measure_mono fun ω hω => ⟨hω.1, ?_⟩
        by_contra hB
        exact hω.2 ((srcS_iff_srcT hW hD hw hB).mp hω.1)
      · rw [Measure.restrict_apply (measurableSet_srcT U A B.val)]
        refine measure_mono fun ω hω => ⟨hω.1, ?_⟩
        by_contra hB
        exact hω.2 ((srcS_iff_srcT hW hD hw hB).mpr hω.1)
  refine (tsum_le_tsum fun A => tsum_le_tsum fun B => hterm A B).trans ?_
  simp only [tsum_add]
  calc _ ≤ ∫⁻ ω, srcPairW L U b c (Auxiliary818.window D ω) ∂ν + ∫⁻ ω, srcPairW L U b c ω ∂ν :=
        add_le_add
          (tsum2_measure_le (fun A B => srcS D U A B.val)
            (fun A B => measurableSet_srcS D U A B.val) Wt _ (indicator_srcS_le L D U b c))
          (tsum2_measure_le (fun A B => srcT U A B.val)
            (fun A B => measurableSet_srcT U A B.val) Wt _ (indicator_srcT_le L U b c))
    _ ≤ ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂ν + ∫⁻ ω, (cubeAll L b ω + cubeAll L c ω) ∂ν :=
        add_le_add (lintegral_mono fun ω => pairW_window_le L D U b c ω)
          (lintegral_mono fun ω => pairW_lat_le L U b c ω)
    _ = _ := (two_mul _).symm

/-- **Source contact families converge**, uniformly on `[0, β₂]`, over the deleted sets and contacts
inside a fixed ball. -/
theorem srcC_tendsto_ball {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (B : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂,
      ‖boxSrcC L β f D U b c - latSrcC L β f U b c‖ ≤ ε := by
  set W := B.biUnion fun b => supBall b L
  set e := ENNReal.ofReal ε
  have he : 0 < e / 8 := ENNReal.div_pos_iff.mpr ⟨(ENNReal.ofReal_pos.mpr hε).ne', by norm_num⟩
  have hQ : quartic L β₂ ≠ ⊤ := (lintegral_encard_pow_lt_top hβ₂ 4).ne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (e / 8) / quartic L β₂)
    (ENNReal.div_pos_iff.mpr ⟨he.ne', hQ⟩).ne'
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h
    rw [h, ENNReal.inv_zero] at hn
    exact not_top_lt hn
  have hQn : quartic L β₂ / n ≤ e / 8 := by
    rw [ENNReal.div_eq_inv_mul, mul_comm]
    exact (mul_le_mul' (le_refl _) hn.le).trans ENNReal.mul_div_le
  set Kc : ℝ≥0∞ := (n : ℝ≥0∞) ^ 3 * W.card
  have hKc : Kc ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    (ENNReal.natCast_ne_top _)
  have hδ : 0 < (e / 8) / Kc := ENNReal.div_pos_iff.mpr ⟨he.ne', hKc⟩
  obtain ⟨R, hR⟩ := uniform_exit_prob hβ₂ hδ
  filter_upwards [eventually_ge_atTop (W.biUnion fun z => supBall z R)]
    with D hD U _ b hb c hc β hβ
  have hW : supBall b L ∪ supBall c L ⊆ W :=
    Finset.union_subset (Finset.subset_biUnion_of_mem (fun b => supBall b L) hb)
      (Finset.subset_biUnion_of_mem (fun b => supBall b L) hc)
  have hD' : ∀ z ∈ W, supBall z R ⊆ D := fun z hz =>
    (Finset.subset_biUnion_of_mem (fun z => supBall z R) hz).trans hD
  have hBad : percolationMeasure L β (srcBad W R) ≤ W.card * ((e / 8) / Kc) := by
    have : srcBad W R = ⋃ z ∈ W, exitSet z R := by
      ext ω
      simp [srcBad]
    rw [this]
    refine (measure_biUnion_finset_le W _).trans ?_
    calc _ ≤ ∑ z ∈ W, (e / 8) / Kc := Finset.sum_le_sum fun z _ => hR R le_rfl β hβ z
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcube (x : Site) : ∫⁻ ω in srcBad W R, cubeAll L x ω ∂percolationMeasure L β ≤
      e / 8 + e / 8 := by
    refine (setLIntegral_cubeAll_le L hβ x _ hn0 (ENNReal.natCast_ne_top n)).trans
      (add_le_add hQn ?_)
    calc (n : ℝ≥0∞) ^ 3 * percolationMeasure L β (srcBad W R)
        ≤ (n : ℝ≥0∞) ^ 3 * (W.card * ((e / 8) / Kc)) := mul_le_mul_right hBad _
      _ = Kc * ((e / 8) / Kc) := by rw [mul_assoc]
      _ ≤ e / 8 := ENNReal.mul_div_le
  refine (norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hε.le).le
  refine (enorm_boxSrcC_sub_le hf hβ₂ hβ D U W b c R hW hD').trans ?_
  rw [lintegral_add_left (measurable_cubeAll L b)]
  calc _ ≤ 2 * ((e / 8 + e / 8) + (e / 8 + e / 8)) :=
        mul_le_mul_right (add_le_add (hcube b) (hcube c)) _
    _ = 8 * (e / 8) := by ring
    _ ≤ e := ENNReal.mul_div_le

end estimates
end Auxiliary2343
end Z6
