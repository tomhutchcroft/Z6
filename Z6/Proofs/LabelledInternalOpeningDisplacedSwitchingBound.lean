module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LabelledInternalOpeningDisplacedSwitchingBoundAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Proofs.ClockGeneratorInternalBondBoundAux6

/-!
# Displaced internal-bond switching bound

The conditional theorem `Z6.labelled_internal_opening_displaced_switching_bound_of_inputs`.

Proof. An internal opening lowers the clock by the number of joined separating bonds, so the test
changes by at most `Lip_d(φ)` times that number. Each joined bond is closed and switched at factor
`a_β⁻¹`; this is done for the displaced weight in
`Z6.Proofs.LabelledInternalOpeningDisplacedSwitchingBoundAux`. The switched configuration is a pair
of distinct clusters with two contacts, bounded by `W(A,A')²`, and the per-site densities are
equated by mass transport. The displaced weight is translation covariant because the vertex-resolved
deficit is.

Use of the inputs: `clock_ordered_contact_switching` is the switching identity of every bond.
`clock_generator_internal_bond_bound` is not needed: its unit-weight conclusion does not carry the
displaced weight, and its pointwise first conjunct is proved for complex tests here.
-/

public section

open MeasureTheory
open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2581

/-- The displaced pair weight `∑_(x',y') f(y'-x') |D^U(x,x';y,y')|`. -/
noncomputable def T (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (U : Finset Site) (x y : Site) :
    ℝ≥0∞ :=
  ∑' x' : Site, ∑' y' : Site, (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ

/-- The displaced exterior weight `g(U; b, c)` of the target. -/
noncomputable def gw (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (U : Finset Site) (b c : Site) :
    ℝ≥0∞ :=
  ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
    ENNReal.ofReal (interaction L ((x : Site) - b)) *
      ENNReal.ofReal (interaction L ((y : Site) - c)) * T L β f U x y

/-- The displaced pair weight of two seeds. -/
noncomputable def S (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (A₀ B₀ : Finset Site) : ℝ≥0∞ :=
  ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
    ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
      T L β f (A₀ ∪ B₀) x y

/-! ### Translation covariance -/

theorem measure_shift (L : ℕ) (β : ℝ≥0) (z : Site) (P : (Bond → Bool) → Prop) :
    percolationMeasure L β {ω | P (shiftConfig z ω)} = percolationMeasure L β {ω | P ω} :=
  (measurePreserving_shiftConfig L β z).measure_preimage_equiv {ω | P ω}

theorem mem_clusterOff_shift (U : Finset Site) (z : Site) (ω : Bond → Bool) (u v : Site) :
    v + z ∈ clusterOff (U.image (· + z)) (shiftConfig z ω) (u + z) ↔ v ∈ clusterOff U ω u := by
  rw [Auxiliary227.clusterOff_shiftConfig]
  exact (add_left_injective z).mem_set_image

theorem vertexDeficit_translate (L : ℕ) (β : ℝ≥0) (U : Finset Site) (z x x' y y' : Site) :
    vertexDeficit L β (U.image (· + z)) (x + z) (x' + z) (y + z) (y' + z) =
      vertexDeficit L β U x x' y y' := by
  unfold vertexDeficit twoPointOff
  have h1 : ∀ u v : Site, percolationMeasure L β
      {ω | v + z ∈ clusterOff (U.image (· + z)) ω (u + z)} =
      percolationMeasure L β {ω | v ∈ clusterOff U ω u} := by
    intro u v
    rw [← measure_shift L β z]
    simp only [mem_clusterOff_shift]
  have h2 : percolationMeasure L β {ω | x' + z ∈ clusterOff (U.image (· + z)) ω (x + z) ∧
      y' + z ∈ clusterOff (U.image (· + z)) ω (y + z) ∧
        y + z ∉ clusterOff (U.image (· + z)) ω (x + z)} =
      percolationMeasure L β {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧
        y ∉ clusterOff U ω x} := by
    rw [← measure_shift L β z]
    simp only [mem_clusterOff_shift]
  rw [h1, h1, h2]

theorem T_translate (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (U : Finset Site) (z x y : Site) :
    T L β f (U.image (· + z)) (x + z) (y + z) = T L β f U x y := by
  unfold T
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun x' => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun y' => ?_
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, vertexDeficit_translate]

theorem gw_covariant (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) : Covariant (gw L β f) := by
  intro A b c z
  unfold gw
  let e : {x : Site // x ∉ A} ≃ {x : Site // x ∉ A.image (· + z)} :=
    { toFun := fun x => ⟨x.1 + z, fun h => x.2 (by
        obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 h
        exact add_right_cancel hwx ▸ hw)⟩
      invFun := fun x => ⟨x.1 - z, fun h => x.2 (Finset.mem_image.2 ⟨_, h, sub_add_cancel _ _⟩)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  show ENNReal.ofReal (interaction L (x.1 + z - (b + z))) *
      ENNReal.ofReal (interaction L (y.1 + z - (c + z))) *
      T L β f (A.image (· + z)) (x.1 + z) (y.1 + z) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, T_translate]

/-! ### The test change -/

theorem enorm_sub_le_lip {E : Type*} [SeminormedAddCommGroup E] (φ : ℕ → E) (m k : ℕ) :
    ‖φ (m + k) - φ m‖ₑ ≤ clockDiscreteLip φ * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ‖φ (m + k + 1) - φ (m + k)‖ₑ ≤ clockDiscreteLip φ := by
      unfold clockDiscreteLip
      exact le_iSup (fun N => ‖φ (N + 1) - φ N‖ₑ) (m + k)
    calc ‖φ (m + (k + 1)) - φ m‖ₑ
        = ‖(φ (m + k + 1) - φ (m + k)) + (φ (m + k) - φ m)‖ₑ := by
          rw [sub_add_sub_cancel, ← add_assoc]
      _ ≤ ‖φ (m + k + 1) - φ (m + k)‖ₑ + ‖φ (m + k) - φ m‖ₑ := eNorm_add_le _ _
      _ ≤ clockDiscreteLip φ + clockDiscreteLip φ * k := add_le_add h1 ih
      _ = clockDiscreteLip φ * ((k + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-! ### The pointwise bound -/

open Classical in
theorem pointwise (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (φ : ℕ → ℂ) (ω : Bond → Bool)
    (hK : (cluster ω 0).Finite) :
    finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
        (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
          ENNReal.ofReal (bondRate L e) *
            ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
          gw L β f F b c) (cluster ω 0) ≤
      ∑' b, if b ∈ cluster ω 0 then clockDiscreteLip φ * Zf L (gw L β f) ω b else 0 := by
  set W := gw L β f with hWdef
  set Lip := clockDiscreteLip φ with hLip
  set F := hK.toFinset with hF
  have hFK : (F : Set Site) = cluster ω 0 := hK.coe_toFinset
  have hfl : ∀ G : Finset Site → ℝ≥0∞, finLift G (cluster ω 0) = G F :=
    fun G => by simp only [finLift, hK, dite_true]; rfl
  rw [hfl]
  rw [tsum_eq_sum (s := F) (fun b hb => Auxiliary631.ite_neg' (by simpa [hF] using hb))]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' : b ∈ cluster ω 0 := by simpa [hF] using hb
  rw [Auxiliary631.ite_pos' hb']
  have hcl : cluster ω b = cluster ω 0 := cluster_eq_of_mem hb'
  have hc_le : ∀ c ∈ F, (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
      ENNReal.ofReal (bondRate L e) *
        ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
        W F b c ≤ Lip * ∑' d, ∑' e, tm L W ω b c d e := by
    intro c hc
    have hc' : c ∈ cluster ω b := by rw [hcl]; simpa [hF] using hc
    have hrow : ∑' d, ∑' e, tm L W ω b c d e = ∑' e : Bond,
        (if ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
          ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b) *
            ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞) else 0) := by
      rw [tsum_comm]
      exact tsum_congr fun e => tsum_d_tm L W ω b c e hc'
    rw [hrow, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine le_trans (tsum_le_tsum (g := fun e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F} =>
      Lip * (if ω e.1 = false ∧ (∀ u ∈ e.1.val, u ∈ cluster ω b) then
          ENNReal.ofReal (bondRate L e.1) * finLift (fun F => W F b c) (cluster ω b) *
            ((Auxiliary631.jset ω b c e.1).ncard : ℝ≥0∞) else 0)) (fun e => ?_))
      (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun e : Bond =>
        Lip * (if ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
          ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b) *
            ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞) else 0)))
    obtain ⟨e, he, heF⟩ := e
    have hin : ∀ u ∈ e.val, u ∈ cluster ω b := fun u hu => by
      rw [hcl, ← hFK]; exact Finset.mem_coe.2 (heF u hu)
    simp only
    rw [Auxiliary631.ite_pos' ⟨he, hin⟩]
    have hfl' : finLift (fun F => W F b c) (cluster ω b) = W F b c := by
      rw [hcl]; exact hfl (fun F => W F b c)
    rw [hfl']
    have hbr : pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (Auxiliary631.jset ω b c e).ncard :=
      Auxiliary631.pivotalDist_bridge hc' he hin
    have hlip : ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ ≤
        Lip * ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞) := by
      rw [hbr, eNorm_sub_rev]
      exact enorm_sub_le_lip φ _ _
    calc ENNReal.ofReal (bondRate L e) *
          ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ * W F b c
        ≤ ENNReal.ofReal (bondRate L e) * (Lip * ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞)) *
            W F b c := by gcongr
      _ = Lip * (ENNReal.ofReal (bondRate L e) * W F b c *
            ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞)) := by ring
  calc ∑ c ∈ F, (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
        ENNReal.ofReal (bondRate L e) *
          ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) * W F b c
      ≤ ∑ c ∈ F, Lip * ∑' d, ∑' e, tm L W ω b c d e := Finset.sum_le_sum hc_le
    _ = Lip * ∑ c ∈ F, ∑' d, ∑' e, tm L W ω b c d e := (Finset.mul_sum _ _ _).symm
    _ ≤ Lip * Zf L W ω b := by
        unfold Zf
        gcongr
        exact sum_le_tsum F

/-! ### Regrouping the switched pair -/

theorem sum_gw (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (A B U : Finset Site) :
    ∑ b ∈ A, ∑ c ∈ B, gw L β f U b c =
      ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
        ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L B y) *
          T L β f U x y := by
  have hJ : ∀ (A : Finset Site) (x : Site), ENNReal.ofReal (attachWeight L A x) =
      ∑ a ∈ A, ENNReal.ofReal (interaction L (x - a)) := fun A x =>
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)
  simp_rw [hJ, Finset.sum_mul_sum, Finset.sum_mul]
  unfold gw
  simp_rw [Auxiliary631.tsum_finsum_comm]

theorem tsum_ite_finset {P : Site → Prop} [DecidablePred P] (s : Finset Site)
    (hs : ∀ c, P c ↔ c ∈ s) (X : Site → ℝ≥0∞) :
    ∑' c, (if P c then X c else 0) = ∑ c ∈ s, X c := by
  rw [tsum_eq_sum (s := s) (fun c hc => Auxiliary631.ite_neg' (fun h => hc ((hs c).1 h)))]
  exact Finset.sum_congr rfl fun c hc => Auxiliary631.ite_pos' ((hs c).2 hc)

open Classical in
theorem group_term (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (A B : Set Site) (hAf : A.Finite)
    (hBf : B.Finite) :
    ∑' c, (if c ∈ B then ∑ b ∈ hAf.toFinset, mergeRate L A B ^ 2 *
        finLift (fun F => gw L β f F b c) (A ∪ B) else 0) =
      mergeRate L A B ^ 2 * finLift (fun A₀ => finLift (fun B₀ => S L β f A₀ B₀) B) A := by
  obtain ⟨AF, rfl⟩ := hAf.exists_finset_coe
  obtain ⟨BF, rfl⟩ := hBf.exists_finset_coe
  have e1 : hAf.toFinset = AF := Finset.coe_injective hAf.coe_toFinset
  rw [e1, finLift_coe, finLift_coe]
  refine (@tsum_ite_finset (fun c => c ∈ (BF : Set Site)) (fun _ => Classical.propDecidable _) BF
    (fun c => Finset.mem_coe) _).trans ?_
  simp_rw [← Finset.coe_union, finLift_coe, ← Finset.mul_sum]
  rw [Finset.sum_comm, sum_gw]
  rfl

open Classical in
theorem Zp_sum_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0) (ω : Bond → Bool)
    (hfin : ∀ x, (cluster ω x).Finite) :
    ∑' b, (if b ∈ cluster ω 0 then Zp L (gw L β f) ω b else 0) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B.val ^ 2 *
          finLift (fun A₀ => finLift (fun B₀ => S L β f A₀ B₀) B.val) (cluster ω 0) := by
  set W := gw L β f
  have hAf := hfin 0
  rw [tsum_eq_sum (s := hAf.toFinset) (fun b hb => Auxiliary631.ite_neg' (by simpa using hb))]
  rw [Finset.sum_congr rfl (fun b hb => Auxiliary631.ite_pos' (show b ∈ cluster ω 0 by simpa using hb))]
  have h2 : ∀ b ∈ hAf.toFinset, Zp L W ω b = ∑' c, if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 *
        finLift (fun F => W F b c) (cluster ω 0 ∪ cluster ω c) else 0 := by
    intro b hb
    have hb' : b ∈ cluster ω 0 := by simpa using hb
    have hcl : cluster ω b = cluster ω 0 := cluster_eq_of_mem hb'
    unfold Zp
    simp only [hcl]
  rw [Finset.sum_congr rfl h2, ← Auxiliary631.tsum_finsum_comm]
  have h3 : ∀ c, ∑ b ∈ hAf.toFinset, (if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 *
        finLift (fun F => W F b c) (cluster ω 0 ∪ cluster ω c) else 0) =
      if c ∉ cluster ω 0 then (fun (B : Set Site) (c : Site) => ∑ b ∈ hAf.toFinset,
        mergeRate L (cluster ω 0) B ^ 2 *
          finLift (fun F => W F b c) (cluster ω 0 ∪ B)) (cluster ω c) c
        else 0 := by
    intro c
    by_cases hc : c ∉ cluster ω 0
    · simp only [Auxiliary631.ite_pos' hc]
    · simp only [Auxiliary631.ite_neg' hc, Finset.sum_const_zero]
  rw [tsum_congr h3]
  refine Eq.trans (Auxiliary631.tsum_group_clusters ω (cluster ω 0) ⟨0, rfl⟩
    (fun (B : Set Site) (c : Site) => ∑ b ∈ hAf.toFinset,
      mergeRate L (cluster ω 0) B ^ 2 * finLift (fun F => W F b c) (cluster ω 0 ∪ B))) ?_
  refine tsum_congr fun B => ?_
  obtain ⟨y, hy⟩ := B.2.1
  have hBf : B.1.Finite := hy ▸ hfin y
  exact group_term L β f (cluster ω 0) B.1 hAf hBf

/-! ### Assembly -/

theorem main_bound (hS : Auxiliary631.SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Site → ℝ≥0) (φ : ℕ → ℂ) :
    rootBracket L β (fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F,
        (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
          ENNReal.ofReal (bondRate L e) *
            ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
          gw L β f F b c) ≤
      clockDiscreteLip φ * (ENNReal.ofReal (switchingFactor L β))⁻¹ *
        rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B.val ^ 2 *
              finLift (fun A₀ => finLift (fun B₀ => S L β f A₀ B₀) B.val) A) := by
  classical
  set μ := percolationMeasure L β
  set Lip := clockDiscreteLip φ
  set s := (ENNReal.ofReal (switchingFactor L β))⁻¹
  set W := gw L β f
  have hW : Covariant W := gw_covariant L β f
  unfold rootBracket
  calc ∫⁻ ω, (finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
        (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
          ENNReal.ofReal (bondRate L e) *
            ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
          W F b c) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) ∂μ
      ≤ ∫⁻ ω, (∑' b, if b ∈ cluster ω 0 then Lip * Zf L W ω b else 0) /
          ((cluster ω 0).encard : ℝ≥0∞) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
        exact ENNReal.div_le_div_right (pointwise L β f φ ω (hω 0)) _
    _ = ∫⁻ ω, Lip * Zf L W ω 0 ∂μ :=
        Auxiliary631.reroot_sum hβ (fun ω b => Lip * Zf L W ω b)
          (fun b => (measurable_Zf L W b).const_mul _)
          (fun a ω b => by simp only [Zf_shift L hW a ω b])
    _ = Lip * ∫⁻ ω, Zf L W ω 0 ∂μ := lintegral_const_mul _ (measurable_Zf L W 0)
    _ ≤ Lip * (s * ∫⁻ ω, Zp L W ω 0 ∂μ) := by
        gcongr
        exact lintegral_Zf_le hS hL hβ0 hβ W
    _ = Lip * s * ∫⁻ ω, (∑' b, if b ∈ cluster ω 0 then Zp L W ω b else 0) /
          ((cluster ω 0).encard : ℝ≥0∞) ∂μ := by
        rw [Auxiliary631.reroot_sum hβ (Zp L W) (measurable_Zp L W) (fun a ω b => Zp_shift L hW a ω b),
          mul_assoc]
    _ = _ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
        rw [Zp_sum_eq L β f ω hω]

end Auxiliary2581

/-- Conditional form of `labelled_internal_opening_displaced_switching_bound`: the inputs
`clock_generator_internal_bond_bound` and `clock_ordered_contact_switching` are the leading
hypotheses. -/
theorem labelled_internal_opening_displaced_switching_bound_of_inputs
    (h_clock_generator_internal_bond_bound : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ0 : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (_hφ : BddAbove (Set.range fun N => |φ N|)),
    open Classical in
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    let internal (ω : Bond → Bool) (A : Set Site) := finLift (fun F =>
      ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
        bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard) ∧
    Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clockDiscreteLip φ < ⊤ ∧ raw < ⊤ ∧ p < ⊤ ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal ∧
    |rootBracketReal L β internal| ≤
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal)
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (allowed : Set Bond) (_hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (_hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Site → ℝ≥0) (φ : ℕ → ℂ) :
    let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
      ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
        ENNReal.ofReal (interaction L ((x : Site) - b)) *
          ENNReal.ofReal (interaction L ((y : Site) - c)) *
          ∑' x' : Site, ∑' y' : Site,
            (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
    let internal := rootBracket L β fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F,
        (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
          ENNReal.ofReal (bondRate L e) *
            ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
          g F b c
    let pairSum := rootBracket L β fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B.val ^ 2 * finLift (fun A₀ => finLift (fun B₀ =>
          ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
            ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
              ∑' x' : Site, ∑' y' : Site,
                (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β (A₀ ∪ B₀) x x' y y'‖ₑ) B.val) A
    internal ≤ clockDiscreteLip φ * (ENNReal.ofReal (switchingFactor L β))⁻¹ * pairSum := by
  intro g internal pairSum
  have _ := h_clock_generator_internal_bond_bound
  have hS : Auxiliary631.SwitchInput := @h_clock_ordered_contact_switching
  exact Auxiliary2581.main_bound hS hL hβ0 hβ f φ

end Z6
