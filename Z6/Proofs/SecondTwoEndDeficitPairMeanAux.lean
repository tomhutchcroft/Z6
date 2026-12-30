module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-!
# Size coupling for the second two-end deficit: helper lemmas

Pointwise coupling inequality, its integrated form for deletion increments of moments, and the
per-pair bound `q_12 ≤ 2 h ζ q_11 + m_1 m_(j+2) / (h ζ)^j`.
-/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate Topology

public section

namespace Z6
namespace Auxiliary534

/-- Real coupling inequality. -/
theorem real_coupling (h a a' ζ : ℝ) (hh : 0 < h) (hζ : 0 ≤ ζ) (_ha' : 0 ≤ a') (haa : a' ≤ a) :
    a ^ 2 - a' ^ 2 ≤ 2 * h * ζ * (a - a') + (if h * ζ < a then a ^ 2 else 0) := by
  have hsub : 0 ≤ a - a' := sub_nonneg.mpr haa
  have hhz : 0 ≤ h * ζ := mul_nonneg hh.le hζ
  by_cases hc : h * ζ < a
  · simp only [hc, ↓reduceIte]
    nlinarith [mul_nonneg hhz hsub, sq_nonneg a', mul_nonneg hh.le hζ]
  · simp only [hc, ↓reduceIte]
    push Not at hc
    nlinarith [mul_nonneg hsub (sub_nonneg.mpr hc), mul_nonneg hsub _ha']

/-- Real form with the truncation replaced by the high moment. -/
theorem real_coupling_moment (h a a' ζ : ℝ) (j : ℕ) (hh : 0 < h) (hζ : 0 < ζ) (ha' : 0 ≤ a')
    (haa : a' ≤ a) :
    a ^ 2 + 2 * (h * ζ) * a' ≤ a' ^ 2 + 2 * (h * ζ) * a + a ^ (j + 2) / (h * ζ) ^ j := by
  have h1 := real_coupling h a a' ζ hh hζ.le ha' haa
  have hpos : 0 < h * ζ := mul_pos hh hζ
  have h2 : (if h * ζ < a then a ^ 2 else 0) ≤ a ^ (j + 2) / (h * ζ) ^ j := by
    by_cases hc : h * ζ < a
    · simp only [hc, ↓reduceIte]
      rw [le_div_iff₀ (pow_pos hpos j), pow_add]
      have : (h * ζ) ^ j ≤ a ^ j := pow_le_pow_left₀ hpos.le hc.le j
      nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left this (sq_nonneg a)]
    · simp only [hc, ↓reduceIte]
      exact div_nonneg (pow_nonneg (ha'.trans haa) _) (pow_nonneg hpos.le _)
  nlinarith

/-- ENNReal form of the coupling inequality. -/
theorem ennreal_coupling (t : ℝ) (ht : 0 < t) (j : ℕ) (a a' : ℝ≥0∞) (haa : a' ≤ a) :
    a ^ 2 + ENNReal.ofReal (2 * t) * a' ≤
      a' ^ 2 + ENNReal.ofReal (2 * t) * a + a ^ (j + 2) * (ENNReal.ofReal t ^ j)⁻¹ := by
  by_cases ha : a = ⊤
  · have : a ^ (j + 2) * (ENNReal.ofReal t ^ j)⁻¹ = ⊤ := by
      rw [ha, ENNReal.top_pow (by omega), ENNReal.top_mul]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [this]; simp
  · have ha'' : a' ≠ ⊤ := ne_top_of_le_ne_top ha haa
    lift a to ℝ≥0 using ha
    lift a' to ℝ≥0 using ha''
    have haa' : (a' : ℝ) ≤ a := by exact_mod_cast haa
    have key := real_coupling_moment 1 (a : ℝ) a' t j one_pos ht a'.coe_nonneg haa'
    simp only [one_mul] at key
    have e : ∀ x : ℝ≥0, (x : ℝ≥0∞) = ENNReal.ofReal x := fun x => (ENNReal.ofReal_coe_nnreal).symm
    simp only [e]
    have hpj : 0 < t ^ j := pow_pos ht j
    have h2 : (0 : ℝ) ≤ 2 * t := by positivity
    have hl : ENNReal.ofReal (a : ℝ) ^ 2 + ENNReal.ofReal (2 * t) * ENNReal.ofReal (a' : ℝ) =
        ENNReal.ofReal ((a : ℝ) ^ 2 + 2 * t * a') := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul h2, ENNReal.ofReal_pow a.coe_nonneg]
    have hr : ENNReal.ofReal (a' : ℝ) ^ 2 + ENNReal.ofReal (2 * t) * ENNReal.ofReal (a : ℝ) +
        ENNReal.ofReal (a : ℝ) ^ (j + 2) * (ENNReal.ofReal t ^ j)⁻¹ =
        ENNReal.ofReal ((a' : ℝ) ^ 2 + 2 * t * a + (a : ℝ) ^ (j + 2) / t ^ j) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul h2, ENNReal.ofReal_pow a'.coe_nonneg,
        ENNReal.ofReal_div_of_pos hpj, ENNReal.ofReal_pow a.coe_nonneg, ENNReal.ofReal_pow ht.le,
        div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    rw [hl, hr]
    exact ENNReal.ofReal_le_ofReal key

theorem measurable_encard_off (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => ((clusterOff U ω x).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)

theorem encard_off_mono {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) :
    ((clusterOff V ω x).encard : ℝ≥0∞) ≤ ((clusterOff U ω x).encard : ℝ≥0∞) :=
  ENat.toENNReal_le.mpr (Set.encard_le_encard (Auxiliary227.clusterOff_mono h ω x))

/-- ENNReal form of the integrated coupling for deletion of `C`. -/
theorem lintegral_coupling {L : ℕ} {β : ℝ≥0} (U C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (t : ℝ) (ht : 0 < t) (j : ℕ) :
    offMoment L β U 2 v + ENNReal.ofReal (2 * t) * offMoment L β (U ∪ C) 1 v ≤
      offMoment L β (U ∪ C) 2 v + ENNReal.ofReal (2 * t) * offMoment L β U 1 v +
        offMoment L β U (j + 2) v * (ENNReal.ofReal t ^ j)⁻¹ := by
  have hsub : U ⊆ U ∪ C := Finset.subset_union_left
  have m1 := measurable_encard_off U v
  have m2 := measurable_encard_off (U ∪ C) v
  unfold offMoment
  simp only [pow_one]
  rw [← lintegral_const_mul _ m2, ← lintegral_add_left (m1.pow_const 2),
    ← lintegral_const_mul _ m1, ← lintegral_mul_const _ (m1.pow_const (j + 2)),
    ← lintegral_add_left (m2.pow_const 2), ← lintegral_add_left (by fun_prop)]
  exact lintegral_mono fun ω => ennreal_coupling t ht j _ _ (encard_off_mono hsub ω v)

theorem offMoment_mono_dom {L : ℕ} {β : ℝ≥0} {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (k : ℕ)
    (v : Fin 6 → ℤ) : offMoment L β V k v ≤ offMoment L β U k v :=
  lintegral_mono fun ω => pow_le_pow_left' (encard_off_mono h ω v) k

theorem increment_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U C : Finset (Fin 6 → ℤ)) (m : ℕ+) (v : Fin 6 → ℤ) :
    0 ≤ momentDeletionIncrement L β U C m v ∧
      momentDeletionIncrement L β U C m v ≤ (offMoment L β U m v).toReal := by
  unfold momentDeletionIncrement
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ U m v).ne
    (offMoment_mono_dom Finset.subset_union_left _ v)), sub_le_self _ ENNReal.toReal_nonneg⟩

/-- Real form of the integrated coupling for deletion of `C`. -/
theorem increment_coupling {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    momentDeletionIncrement L β U C 2 v ≤
      2 * t * momentDeletionIncrement L β U C 1 v +
        (offMoment L β U (j + 2) v).toReal / t ^ j := by
  have h := lintegral_coupling (L := L) (β := β) U C v t ht j
  have f := fun k (V : Finset (Fin 6 → ℤ)) => Auxiliary47.offMoment_lt_top hβ V k v
  have hpj : (ENNReal.ofReal t ^ j)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne')
  have hr : offMoment L β (U ∪ C) 2 v + ENNReal.ofReal (2 * t) * offMoment L β U 1 v +
      offMoment L β U (j + 2) v * (ENNReal.ofReal t ^ j)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨(f _ _).ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f _ _).ne⟩,
      ENNReal.mul_ne_top (f _ _).ne hpj⟩
  have h2 := ENNReal.toReal_mono hr h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨(f _ _).ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f _ _).ne⟩)
      (ENNReal.mul_ne_top (f _ _).ne hpj),
    ENNReal.toReal_add (f _ _).ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f _ _).ne),
    ENNReal.toReal_add (f _ _).ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f _ _).ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht.le] at h2
  unfold momentDeletionIncrement
  simp only [PNat.val_ofNat]
  rw [← div_eq_mul_inv] at h2
  linarith

theorem finLift_card_eq (g : Finset (Fin 6 → ℤ) → ℝ) (K : Set (Fin 6 → ℤ)) (hK : K.Finite) :
    finLift (fun C => (C.card : ℝ) * g C) K = ((K.encard : ℝ≥0∞).toReal) * g hK.toFinset := by
  simp only [finLift, hK, dite_true]
  congr 1
  rw [hK.encard_eq_coe_toFinset_card]
  simp

theorem finLift_card_inf (g : Finset (Fin 6 → ℤ) → ℝ) (K : Set (Fin 6 → ℤ)) (hK : ¬ K.Finite) :
    finLift (fun C => (C.card : ℝ) * g C) K = 0 ∧ ((K.encard : ℝ≥0∞).toReal) = 0 := by
  refine ⟨by simp [finLift, hK], ?_⟩
  have : K.encard = ⊤ := Set.encard_eq_top_iff.mpr hK
  simp [this]

/-- The exposed-cluster identity at order `m`. -/
theorem exposure_identity {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (m : ℕ+) :
    Integrable (fun ω => finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u))
      (percolationMeasure L β) ∧
    offDeficit L β U 1 m u v = ∫ ω, finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u)
      ∂percolationMeasure L β := by
  obtain ⟨-, hI, -, -, hEq, -⟩ := exterior_deficit_by_root_exposure_of_inputs
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE) L β hβ U u v m 0
  exact ⟨hI, hEq⟩

/-- Mean of the root cluster size. -/
theorem integral_encard_off {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) :
    Integrable (fun ω => ((clusterOff U ω u).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    ∫ ω, ((clusterOff U ω u).encard : ℝ≥0∞).toReal ∂percolationMeasure L β =
      (offMoment L β U 1 u).toReal := by
  have hm := measurable_encard_off U u
  have hfin : ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ U 1 u
    unfold offMoment at this
    simpa only [pow_one] using this.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  simp [offMoment]

theorem OT_pointwise {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (t : ℝ) (ht : 0 < t) (j : ℕ) (ω : Bond → Bool) :
    let OT := fun (m : ℕ+) => finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u)
    let Eu := ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (∀ m : ℕ+, 0 ≤ OT m ∧ OT m ≤ Eu * (offMoment L β U m v).toReal) ∧
    OT 2 ≤ 2 * t * OT 1 + Eu * ((offMoment L β U (j + 2) v).toReal / t ^ j) := by
  intro OT Eu
  by_cases hK : (clusterOff U ω u).Finite
  · have e := fun (m : ℕ+) => finLift_card_eq
      (fun C => momentDeletionIncrement L β U C m v) _ hK
    have hE : 0 ≤ Eu := ENNReal.toReal_nonneg
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ finLift _ _ ∧ finLift _ _ ≤ _
      rw [e m]
      exact ⟨mul_nonneg hE (increment_nonneg hβ U _ m v).1,
        mul_le_mul_of_nonneg_left (increment_nonneg hβ U _ m v).2 hE⟩
    · show finLift _ _ ≤ 2 * t * finLift _ _ + _
      rw [e 2, e 1]
      have := increment_coupling hβ U hK.toFinset v t ht j
      nlinarith [mul_le_mul_of_nonneg_left this hE]
  · obtain ⟨_, h1⟩ := finLift_card_inf
      (fun C => momentDeletionIncrement L β U C 1 v) _ hK
    have hEu : Eu = 0 := h1
    have h3 : ∀ m : ℕ+, finLift (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v)
        (clusterOff U ω u) = 0 := fun m =>
      (finLift_card_inf (fun C => momentDeletionIncrement L β U C m v) _ hK).1
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ finLift _ _ ∧ finLift _ _ ≤ _
      rw [h3 m, hEu]; simp
    · show finLift _ _ ≤ 2 * t * finLift _ _ + _
      rw [h3 2, h3 1, hEu]; simp

/-- Per-pair bounds on the two-root deficits. -/
theorem pair_deficit_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    (∀ m : ℕ+, 0 ≤ offDeficit L β U 1 m u v ∧
      offDeficit L β U 1 m u v ≤ (offMoment L β U 1 u).toReal * (offMoment L β U m v).toReal) ∧
    offDeficit L β U 1 2 u v ≤ 2 * t * offDeficit L β U 1 1 u v +
      (offMoment L β U 1 u).toReal * ((offMoment L β U (j + 2) v).toReal / t ^ j) := by
  obtain ⟨hEi, hEv⟩ := integral_encard_off hβ U u
  have hpt := OT_pointwise hβ U u v t ht j
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨hi, he⟩ := exposure_identity hβ U u v m
    rw [he]
    refine ⟨integral_nonneg fun ω => (hpt ω).1 m |>.1, ?_⟩
    calc _ ≤ ∫ ω, ((clusterOff U ω u).encard : ℝ≥0∞).toReal * (offMoment L β U m v).toReal
          ∂percolationMeasure L β :=
          integral_mono hi (hEi.mul_const _) fun ω => ((hpt ω).1 m).2
      _ = _ := by rw [integral_mul_const, hEv]
  · obtain ⟨hi2, he2⟩ := exposure_identity hβ U u v 2
    obtain ⟨hi1, he1⟩ := exposure_identity hβ U u v 1
    rw [show ((2 : ℕ+) : ℕ) = 2 from rfl] at he2
    rw [show ((1 : ℕ+) : ℕ) = 1 from rfl] at he1
    rw [he2, he1]
    calc _ ≤ ∫ ω, (2 * t * finLift
            (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C 1 v) (clusterOff U ω u) +
            ((clusterOff U ω u).encard : ℝ≥0∞).toReal *
              ((offMoment L β U (j + 2) v).toReal / t ^ j)) ∂percolationMeasure L β :=
          integral_mono hi2 ((hi1.const_mul _).add (hEi.mul_const _)) fun ω => (hpt ω).2
      _ = _ := by
          rw [integral_add (hi1.const_mul _) (hEi.mul_const _), integral_const_mul,
            integral_mul_const, hEv]

/-- Abstract double-sum comparison. -/
theorem double_sum_le {ι : Type*} (f g : ι → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hfs : Summable f) (hgs : Summable g) (q1 q2 : ι → ι → ℝ) (c K B : ℝ) (h1 : ∀ x y, 0 ≤ q1 x y ∧ q1 x y ≤ B) (h2 : ∀ x y, 0 ≤ q2 x y ∧ q2 x y ≤ B)
    (hle : ∀ x y, q2 x y ≤ c * q1 x y + K) :
    (∑' x, ∑' y, f x * g y * q2 x y) ≤
      c * (∑' x, ∑' y, f x * g y * q1 x y) + K * ((∑' x, f x) * ∑' y, g y) := by
  have hin : ∀ (q : ι → ι → ℝ), (∀ x y, 0 ≤ q x y ∧ q x y ≤ B) →
      ∀ x, Summable fun y => f x * g y * q x y := fun q hq x =>
    Summable.of_nonneg_of_le (fun y => mul_nonneg (mul_nonneg (hf0 x) (hg0 y)) (hq x y).1)
      (fun y => mul_le_mul_of_nonneg_left (hq x y).2 (mul_nonneg (hf0 x) (hg0 y)))
      ((hgs.mul_left (f x)).mul_right B)
  have hout : ∀ (q : ι → ι → ℝ), (∀ x y, 0 ≤ q x y ∧ q x y ≤ B) →
      Summable fun x => ∑' y, f x * g y * q x y := fun q hq =>
    Summable.of_nonneg_of_le
      (fun x => tsum_nonneg fun y => mul_nonneg (mul_nonneg (hf0 x) (hg0 y)) (hq x y).1)
      (fun x => by
        calc _ ≤ ∑' y, f x * g y * B :=
              (hin q hq x).tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hq x y).2
                (mul_nonneg (hf0 x) (hg0 y))) ((hgs.mul_left (f x)).mul_right B)
          _ = f x * ((∑' y, g y) * B) := by
              rw [tsum_mul_right, tsum_mul_left, mul_assoc])
      (hfs.mul_right _)
  have hinner : ∀ x, (∑' y, f x * g y * q2 x y) ≤
      c * (∑' y, f x * g y * q1 x y) + K * (f x * ∑' y, g y) := by
    intro x
    have hs : Summable fun y => c * (f x * g y * q1 x y) + K * (f x * g y) :=
      ((hin q1 h1 x).mul_left c).add ((hgs.mul_left (f x)).mul_left K)
    calc _ ≤ ∑' y, (c * (f x * g y * q1 x y) + K * (f x * g y)) := by
          refine (hin q2 h2 x).tsum_le_tsum (fun y => ?_) hs
          have := mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (hf0 x) (hg0 y))
          nlinarith
      _ = _ := by
          rw [(((hin q1 h1 x).mul_left c).tsum_add ((hgs.mul_left (f x)).mul_left K)),
            tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hs2 : Summable fun x => c * (∑' y, f x * g y * q1 x y) + K * (f x * ∑' y, g y) :=
    ((hout q1 h1).mul_left c).add ((hfs.mul_right (∑' y, g y)).mul_left K)
  calc _ ≤ ∑' x, (c * (∑' y, f x * g y * q1 x y) + K * (f x * ∑' y, g y)) :=
        (hout q2 h2).tsum_le_tsum hinner hs2
    _ = _ := by
        rw [((hout q1 h1).mul_left c).tsum_add
          ((hfs.mul_right (∑' y, g y)).mul_left K)]
        rw [tsum_mul_left, tsum_mul_left, tsum_mul_right]

theorem tsum_interaction_le_one' (L : ℕ) : (∑' w : Fin 6 → ℤ, interaction L w) ≤ 1 := by
  cases L with
  | zero => simp [interaction]
  | succ k =>
      rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) (by omega)]

theorem summable_attachWeight (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Summable (attachWeight L A) := by
  unfold attachWeight
  exact summable_sum fun a _ => (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

theorem tsum_attachWeight_le (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    ∑' x, attachWeight L A x ≤ A.card := by
  unfold attachWeight
  have : ∀ a : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, interaction L (x - a) ≤ 1 := fun a => by
    exact ((Equiv.subRight a).tsum_eq (interaction L)).le.trans (tsum_interaction_le_one' L)
  have hsw := Summable.tsum_finsetSum (s := A) (f := fun a (x : Fin 6 → ℤ) => interaction L (x - a))
    fun a _ => (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  rw [hsw]
  calc _ ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum fun a _ => this a
    _ = _ := by simp

theorem off_le_vol {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) :
    (offMoment L β U k x).toReal ≤ (volumeMoment L β k).toReal := by
  by_cases hx : x ∈ U
  · by_cases hk : k = 0
    · subst hk
      exact ENNReal.toReal_mono (volumeMoment_lt_top hβ 0).ne
        (by simp [offMoment, volumeMoment])
    · simp [offMoment_of_mem L β hx hk]
  · exact ENNReal.toReal_mono (volumeMoment_lt_top hβ k).ne
      (Auxiliary49.offMoment_le_volumeMoment L β U k x hx)

/-- Size coupling for the normalized two-end deficit, with a given high-moment bound. -/
theorem clock_pair_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (A F : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) (hF : F.Nonempty)
    (h : ℝ) (hh : 0 < h) (j : ℕ) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hV : (volumeMoment L β (j + 2)).toReal ≤ Cm * (chiReal L β * zetaReal L β ^ (j + 1))) :
    clockPairDeficit L β 2 A F ≤ 2 * h * clockPairDeficit L β 1 A F +
      Cm * (flowG L β ^ 2)⁻¹ * h ^ (-(j : ℤ)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set G := flowG L β with hG
  set χ := chiReal L β with hχdef
  set ζ := zetaReal L β with hζdef
  have e1 : clockPairDeficit L β 1 A F =
      (∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, attachWeight L A x * attachWeight L F y *
        offDeficit L β (A ∪ F) 1 1 x y) / ((G * χ) ^ 2 * A.card * F.card) := by
    unfold clockPairDeficit
    simp
    rfl
  have e2 : clockPairDeficit L β 2 A F =
      (∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, attachWeight L A x * attachWeight L F y *
        offDeficit L β (A ∪ F) 1 2 x y) / ((G * χ) ^ 2 * A.card * F.card * ζ) := by
    unfold clockPairDeficit
    simp
    rfl
  rw [e1, e2]
  by_cases hG0 : G = 0
  · simp [hG0]
  have hD : 0 < (G * χ) ^ 2 * A.card * F.card := by positivity
  set t := h * ζ with ht
  have htpos : 0 < t := mul_pos hh hζ
  set V1 := (volumeMoment L β 1).toReal
  set V2 := (volumeMoment L β 2).toReal
  have hV1 : V1 = χ := by
    simp [V1, volumeMoment_one, chiReal_coe, hχdef]
  have hV0 : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hV20 : 0 ≤ V2 := ENNReal.toReal_nonneg
  have hpt := fun x y => pair_deficit_bound hβ (A ∪ F) x y t htpos j
  have hm1 : ∀ x, (offMoment L β (A ∪ F) 1 x).toReal ≤ χ := fun x => by
    rw [← hV1]; exact off_le_vol hβ _ 1 x
  have hmk : ∀ (k : ℕ) y, (offMoment L β (A ∪ F) k y).toReal ≤ (volumeMoment L β k).toReal :=
    fun k y => off_le_vol hβ _ k y
  have hmj : ∀ y, (offMoment L β (A ∪ F) (j + 2) y).toReal ≤ Cm * (χ * ζ ^ (j + 1)) :=
    fun y => (hmk _ y).trans hV
  have hmo : ∀ x, 0 ≤ (offMoment L β (A ∪ F) 1 x).toReal := fun x => ENNReal.toReal_nonneg
  set K : ℝ := χ * (Cm * (χ * ζ ^ (j + 1)) / t ^ j) with hK
  have hK0 : 0 ≤ K := by positivity
  have hS := double_sum_le (attachWeight L A) (attachWeight L F)
    (attachWeight_nonneg L A) (attachWeight_nonneg L F) (summable_attachWeight L A)
    (summable_attachWeight L F)
    (fun x y => offDeficit L β (A ∪ F) 1 1 x y) (fun x y => offDeficit L β (A ∪ F) 1 2 x y)
    (2 * t) K (χ * (V1 + V2))
    (fun x y => ⟨((hpt x y).1 1).1, by
      refine ((hpt x y).1 1).2.trans ?_
      have h1 := mul_le_mul (hm1 x) (hmk 1 y) ENNReal.toReal_nonneg hχ.le
      have h2 : χ * V1 ≤ χ * (V1 + V2) := by nlinarith
      exact le_trans (by simpa using h1) h2⟩)
    (fun x y => ⟨((hpt x y).1 2).1, by
      refine ((hpt x y).1 2).2.trans ?_
      have h1 := mul_le_mul (hm1 x) (hmk 2 y) ENNReal.toReal_nonneg hχ.le
      have h2 : χ * V2 ≤ χ * (V1 + V2) := by nlinarith
      exact le_trans (by simpa using h1) h2⟩)
    (fun x y => by
      refine (hpt x y).2.trans ?_
      have := mul_le_mul (hm1 x) (div_le_div_of_nonneg_right (hmj y) (pow_nonneg htpos.le j))
        (div_nonneg ENNReal.toReal_nonneg (pow_nonneg htpos.le j)) hχ.le
      linarith)
  have hsum : (∑' x, attachWeight L A x) * (∑' y, attachWeight L F y) ≤ A.card * F.card :=
    mul_le_mul (tsum_attachWeight_le L A) (tsum_attachWeight_le L F)
      (tsum_nonneg (attachWeight_nonneg L F)) hAc.le
  have hS' := hS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hK0))
  set S1 := ∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, attachWeight L A x * attachWeight L F y *
    offDeficit L β (A ∪ F) 1 1 x y
  set S2 := ∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, attachWeight L A x * attachWeight L F y *
    offDeficit L β (A ∪ F) 1 2 x y
  have hDz : 0 < (G * χ) ^ 2 * A.card * F.card * ζ := by positivity
  have hfin : (2 * t * S1 + K * (A.card * F.card)) / ((G * χ) ^ 2 * A.card * F.card * ζ) =
      2 * h * (S1 / ((G * χ) ^ 2 * A.card * F.card)) + Cm * (G ^ 2)⁻¹ * h ^ (-(j : ℤ)) := by
    rw [zpow_neg, zpow_natCast, hK, ht, mul_pow]
    have : ζ ^ (j + 1) = ζ ^ j * ζ := pow_succ ζ j
    rw [this]
    have hh' : h ^ j ≠ 0 := (pow_pos hh j).ne'
    have hz' : ζ ^ j ≠ 0 := (pow_pos hζ j).ne'
    field_simp
  calc _ ≤ _ := div_le_div_of_nonneg_right hS' hDz.le
    _ = _ := hfin

end Auxiliary534
end Z6

end
