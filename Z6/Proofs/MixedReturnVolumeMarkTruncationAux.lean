module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.LastVisitPairDeletionBoundAux

@[expose] public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary415

abbrev Site := Fin 6 → ℤ

/-- The numerator of the pair bracket. -/
noncomputable def pairNum (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C * F A C)

theorem pairNum_mono_on {L : ℕ} {β : ℝ≥0} {F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ ω : Bond → Bool, ∀ C ∈ clusters ω, C ≠ cluster ω 0 →
      F (cluster ω 0) C ≤ F' (cluster ω 0) C) : pairNum L β F ≤ pairNum L β F' := by
  unfold pairNum rootBracket
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  exact tsum_le_tsum fun C => mul_le_mul_right (h ω C C.2.1 C.2.2) _

theorem pairNum_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairNum L β (fun A C => F A C + G A C) = pairNum L β F + pairNum L β G := by
  unfold pairNum
  have := Auxiliary45.rootBracket_pair_add (L := L) (β := β) hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)
  simp only [mul_add]
  exact this

theorem pairNum_const_mul {L : ℕ} {β : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairNum L β (fun A C => c * F A C) = c * pairNum L β F := by
  unfold pairNum rootBracket
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun C => ?_
  ring

theorem mul_div_cancel_left_ennreal {a : ℝ≥0∞} (X : ℝ≥0∞) (h0 : a ≠ 0) (ht : a ≠ ⊤) :
    a * X / a = X := by
  rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel h0 ht, one_mul]

theorem pair_marginals {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ f : Set Site → ℝ≥0∞, pairNum L β (fun A _ => f A) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set Site → ℝ≥0∞, (∀ (z : Site) (K : Set Site), f ((· + z) '' K) = f K) →
      pairNum L β (fun _ B => f B) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) := by
  obtain ⟨-, -, -, -, hl, hr⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL1 hβ
  exact ⟨fun f => hl f, fun f hf => hr f hf⟩

theorem volumeBiased_mono_pt {L : ℕ} {β : ℝ≥0} {F F' : Set Site → ℝ≥0∞}
    (h : ∀ K, F K ≤ F' K) : volumeBiased L β F ≤ volumeBiased L β F' := by
  unfold volumeBiased
  gcongr with ω
  exact h _

/-- `E_pair φ(A) ≤ G⁻¹ Ê φ` when `D₁ ≤ G⁻¹`. -/
theorem pair_left_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hD : ∀ K : Set Site, ENNReal.ofReal (finLift (attachRate L β 1) K) ≤
      ENNReal.ofReal (flowG L β)⁻¹) (φ : Set Site → ℝ≥0∞) :
    pairNum L β (fun A _ => φ A) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β φ := by
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hn0 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  rw [(pair_marginals hL1 hβ).1 φ, mul_div_cancel_left_ennreal _ hn0 ENNReal.ofReal_ne_top]
  calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal (flowG L β)⁻¹ * φ K) :=
        volumeBiased_mono_pt fun K => mul_le_mul_left (hD K) _
    _ = _ := volumeBiased_const_mul hβ _ _

theorem pair_right_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hD : ∀ K : Set Site, ENNReal.ofReal (finLift (attachRate L β 1) K) ≤
      ENNReal.ofReal (flowG L β)⁻¹) (φ : Set Site → ℝ≥0∞)
    (hφ : ∀ (z : Site) (K : Set Site), φ ((· + z) '' K) = φ K) :
    pairNum L β (fun _ B => φ B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β φ := by
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hn0 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  rw [(pair_marginals hL1 hβ).2 φ hφ, mul_div_cancel_left_ennreal _ hn0 ENNReal.ofReal_ne_top]
  calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal (flowG L β)⁻¹ * φ K) :=
        volumeBiased_mono_pt fun K => mul_le_mul_left (hD K) _
    _ = _ := volumeBiased_const_mul hβ _ _

theorem sum_attachWeight {L : ℕ} (hL1 : 1 ≤ L) (A : Finset Site) :
    ∑' x : Site, ENNReal.ofReal (attachWeight L A x) = A.card := by
  have hrow (a : Site) :
      ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Site, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL1]
        simp
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Bridge.interaction_nonneg L _),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem off_le_vm (L : ℕ) (β : ℝ≥0) (U : Finset Site) {k : ℕ} (hk : k ≠ 0) (x : Site) :
    offMoment L β U k x ≤ volumeMoment L β k := by
  by_cases hx : x ∈ U
  · rw [offMoment_of_mem L β hx hk]; exact zero_le
  · exact Auxiliary49.offMoment_le_volumeMoment L β U k x hx

theorem tsum_weight_off_le {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) (A U : Finset Site) {k : ℕ}
    (hk : k ≠ 0) :
    ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β U k v ≤
      A.card * volumeMoment L β k := by
  calc _ ≤ ∑' v, ENNReal.ofReal (attachWeight L A v) * volumeMoment L β k :=
        tsum_le_tsum fun v => mul_le_mul_right (off_le_vm L β U hk v) _
    _ = _ := by rw [ENNReal.tsum_mul_right, sum_attachWeight hL1]

theorem pt_ineq (a a' t : ℝ≥0∞) (ht : t ≠ ⊤) (h : a' ≤ a) :
    a ^ 2 + 2 * t * a' ≤ a' ^ 2 + 2 * t * a + (if t < a then a ^ 2 else 0) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have : t < ⊤ := lt_top_iff_ne_top.2 ht
    simp [this]
  have ha' : a' ≠ ⊤ := ne_top_of_le_ne_top ha h
  lift a to ℝ≥0 using ha
  lift a' to ℝ≥0 using ha'
  lift t to ℝ≥0 using ht
  have h' : a' ≤ a := by exact_mod_cast h
  by_cases hta : t < a
  · have : ((t : ℝ≥0∞) < (a : ℝ≥0∞)) := by exact_mod_cast hta
    simp only [this, ite_true]
    have key : (a : ℝ≥0) ^ 2 + 2 * t * a' ≤ a' ^ 2 + 2 * t * a + a ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have := NNReal.coe_le_coe.2 h'
      nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg a', NNReal.coe_nonneg a, sq_nonneg (a':ℝ)]
    exact_mod_cast key
  · have : ¬ ((t : ℝ≥0∞) < (a : ℝ≥0∞)) := by exact_mod_cast hta
    simp only [this, ite_false, add_zero]
    have key : (a : ℝ≥0) ^ 2 + 2 * t * a' ≤ a' ^ 2 + 2 * t * a := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have h1 := NNReal.coe_le_coe.2 h'
      have h2 : (a : ℝ) ≤ t := by exact_mod_cast not_lt.1 hta
      nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg a', NNReal.coe_nonneg a]
    exact_mod_cast key

/-- The numerator of `ρ`. -/
noncomputable def tailNum (L : ℕ) (β : ℝ≥0) (A : Finset Site) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (attachWeight L A x) *
    ∫⁻ ω in {ω | t < ((clusterOff A ω x).encard : ℝ≥0∞)},
      ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β

theorem measurable_encard_off (A : Finset Site) (x : Site) :
    Measurable (fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞)) :=
  Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)

theorem tail_int_le_off (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x : Site) (t : ℝ≥0∞) :
    ∫⁻ ω in {ω | t < ((clusterOff A ω x).encard : ℝ≥0∞)},
      ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β ≤
      offMoment L β A 2 x :=
  setLIntegral_le_lintegral _ _

theorem tail_int_le_markov (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x : Site) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht : t ≠ ⊤) (Q : ℕ) :
    ∫⁻ ω in {ω | t < ((clusterOff A ω x).encard : ℝ≥0∞)},
      ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β ≤
      t⁻¹ ^ Q * offMoment L β A (Q + 2) x := by
  have hS : MeasurableSet {ω : Bond → Bool | t < ((clusterOff A ω x).encard : ℝ≥0∞)} :=
    measurableSet_lt measurable_const (measurable_encard_off A x)
  calc _ ≤ ∫⁻ ω in {ω : Bond → Bool | t < ((clusterOff A ω x).encard : ℝ≥0∞)},
        t⁻¹ ^ Q * ((clusterOff A ω x).encard : ℝ≥0∞) ^ (Q + 2) ∂percolationMeasure L β := by
        refine setLIntegral_mono' hS fun ω hω => ?_
        have hω' : t < ((clusterOff A ω x).encard : ℝ≥0∞) := hω
        have h1 : 1 ≤ t⁻¹ * ((clusterOff A ω x).encard : ℝ≥0∞) := by
          calc (1 : ℝ≥0∞) = t⁻¹ * t := (ENNReal.inv_mul_cancel ht0 ht).symm
            _ ≤ _ := mul_le_mul_right hω'.le _
        calc ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2
            = 1 * ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 := (one_mul _).symm
          _ ≤ (t⁻¹ * ((clusterOff A ω x).encard : ℝ≥0∞)) ^ Q *
              ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 :=
            mul_le_mul_left (one_le_pow₀ h1) _
          _ = _ := by rw [mul_pow, mul_assoc, ← pow_add]
    _ ≤ ∫⁻ ω, t⁻¹ ^ Q * ((clusterOff A ω x).encard : ℝ≥0∞) ^ (Q + 2) ∂percolationMeasure L β :=
        setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ht0))]
        rfl

theorem tailNum_le {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht : t ≠ ⊤) (Q : ℕ) :
    tailNum L β A t ≤ t⁻¹ ^ Q * (A.card * volumeMoment L β (Q + 2)) := by
  calc tailNum L β A t ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (t⁻¹ ^ Q * volumeMoment L β (Q + 2)) :=
        tsum_le_tsum fun x => mul_le_mul_right
          ((tail_int_le_markov L β A x ht0 ht Q).trans
            (mul_le_mul_right (off_le_vm L β A (by omega : Q + 2 ≠ 0) x) _)) _
    _ = _ := by rw [ENNReal.tsum_mul_right, sum_attachWeight hL1]; ring

theorem off_ineq (L : ℕ) (β : ℝ≥0) (A B : Finset Site) (v : Site) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    offMoment L β A 2 v + 2 * t * offMoment L β (A ∪ B) 1 v ≤
      offMoment L β (A ∪ B) 2 v + 2 * t * offMoment L β A 1 v +
        ∫⁻ ω in {ω | t < ((clusterOff A ω v).encard : ℝ≥0∞)},
          ((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
  have hmA := measurable_encard_off A v
  have hmU := measurable_encard_off (A ∪ B) v
  have hS : MeasurableSet {ω : Bond → Bool | t < ((clusterOff A ω v).encard : ℝ≥0∞)} :=
    measurableSet_lt measurable_const hmA
  have hle : ∀ ω : Bond → Bool,
      ((clusterOff (A ∪ B) ω v).encard : ℝ≥0∞) ≤ ((clusterOff A ω v).encard : ℝ≥0∞) := fun ω =>
    ENat.toENNReal_le.2 (Set.encard_le_encard (Auxiliary227.clusterOff_mono Finset.subset_union_left ω v))
  have h2t : 2 * t ≠ ⊤ := ENNReal.mul_ne_top (by simp) ht
  have hind : ∫⁻ ω in {ω | t < ((clusterOff A ω v).encard : ℝ≥0∞)},
        ((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β =
      ∫⁻ ω, (if t < ((clusterOff A ω v).encard : ℝ≥0∞) then
        ((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply]
  rw [hind]
  unfold offMoment
  simp only [pow_one]
  calc _ = ∫⁻ ω, ((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β +
        ∫⁻ ω, 2 * t * ((clusterOff (A ∪ B) ω v).encard : ℝ≥0∞) ∂percolationMeasure L β := by
        rw [lintegral_const_mul' _ _ h2t]
    _ ≤ ∫⁻ ω, (((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 +
        2 * t * ((clusterOff (A ∪ B) ω v).encard : ℝ≥0∞)) ∂percolationMeasure L β :=
        le_lintegral_add _ _
    _ ≤ ∫⁻ ω, (((clusterOff (A ∪ B) ω v).encard : ℝ≥0∞) ^ 2 +
        2 * t * ((clusterOff A ω v).encard : ℝ≥0∞) +
        (if t < ((clusterOff A ω v).encard : ℝ≥0∞) then
        ((clusterOff A ω v).encard : ℝ≥0∞) ^ 2 else 0)) ∂percolationMeasure L β :=
        lintegral_mono fun ω => pt_ineq _ _ _ ht (hle ω)
    _ = _ := by
        have hF : Measurable fun ω : Bond → Bool => ((clusterOff (A ∪ B) ω v).encard : ℝ≥0∞) ^ 2 +
            2 * t * ((clusterOff A ω v).encard : ℝ≥0∞) :=
          (hmU.pow_const 2).add (hmA.const_mul _)
        rw [lintegral_add_left hF, lintegral_add_left (hmU.pow_const 2),
          lintegral_const_mul' _ _ h2t]

theorem tsum_off_ineq {L : ℕ} (A B : Finset Site) (β : ℝ≥0) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A 2 v) +
      2 * t * ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β (A ∪ B) 1 v ≤
    (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β (A ∪ B) 2 v) +
      2 * t * (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A 1 v) +
        tailNum L β A t := by
  unfold tailNum
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun v => ?_
  have := off_ineq L β A B v ht
  calc _ = ENNReal.ofReal (attachWeight L A v) *
        (offMoment L β A 2 v + 2 * t * offMoment L β (A ∪ B) 1 v) := by ring
    _ ≤ ENNReal.ofReal (attachWeight L A v) * _ := mul_le_mul_right this _
    _ = _ := by ring

theorem attachWeight_nonneg (L : ℕ) (A : Finset Site) (v : Site) : 0 ≤ attachWeight L A v :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem tsum_ne_top {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) (A U : Finset Site) {k : ℕ} (hk : k ≠ 0)
    (hv : volumeMoment L β k < ⊤) :
    ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β U k v ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hv.ne)
    (tsum_weight_off_le hL1 β A U hk)

theorem contactLossNum_eq {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) (A B : Finset Site) {k : ℕ}
    (hk : k ≠ 0) (hv : volumeMoment L β k < ⊤) :
    contactLossNum L β k A B =
      (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A k v).toReal -
      (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β (A ∪ B) k v).toReal := by
  have hterm (U : Finset Site) (v : Site) :
      (ENNReal.ofReal (attachWeight L A v) * offMoment L β U k v).toReal =
        attachWeight L A v * (offMoment L β U k v).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A v)]
  have hsum (U : Finset Site) :
      Summable fun v => attachWeight L A v * (offMoment L β U k v).toReal := by
    simpa only [hterm] using ENNReal.summable_toReal (tsum_ne_top hL1 β A U hk hv)
  have hval (U : Finset Site) :
      (∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β U k v).toReal =
        ∑' v, attachWeight L A v * (offMoment L β U k v).toReal := by
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (tsum_ne_top hL1 β A U hk hv))]
    exact tsum_congr (hterm U)
  rw [hval, hval, ← (hsum A).tsum_sub (hsum (A ∪ B))]
  unfold contactLossNum
  exact tsum_congr fun v => by ring

theorem real_step (X2 X2' X1 X1' T b ζ Dn : ℝ) (hζ : 0 < ζ) (hDn : 0 < Dn)
    (h : X2 + 2 * (b * ζ) * X1' ≤ X2' + 2 * (b * ζ) * X1 + T) :
    (X2 - X2') / (Dn * ζ) ≤ 2 * b * ((X1 - X1') / Dn) + T / (Dn * ζ) := by
  have e4 : 2 * b * ((X1 - X1') / Dn) = (2 * (b * ζ) * (X1 - X1')) / (Dn * ζ) := by
    field_simp
  rw [e4, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem loss_ineq {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hv1 : volumeMoment L β 1 < ⊤) (hv2 : volumeMoment L β 2 < ⊤)
    {b : ℝ} (hb : 0 ≤ b) (A B : Finset Site) (hA : A.Nonempty) :
    contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B +
      (tailNum L β A (ENNReal.ofReal (b * zetaReal L β)) /
        ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β * A.card)).toReal := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have ht : ENNReal.ofReal (b * zetaReal L β) ≠ ⊤ := ENNReal.ofReal_ne_top
  set t := ENNReal.ofReal (b * zetaReal L β) with htdef
  have hmain := tsum_off_ineq (L := L) A B β ht
  have hT : tailNum L β A t ≤ ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A 2 v :=
    tsum_le_tsum fun v => mul_le_mul_right (tail_int_le_off L β A v t) _
  have hN2 := tsum_ne_top hL1 β A A (k := 2) (by norm_num) hv2
  have hN2' := tsum_ne_top hL1 β A (A ∪ B) (k := 2) (by norm_num) hv2
  have hN1 := tsum_ne_top hL1 β A A (k := 1) (by norm_num) hv1
  have hN1' := tsum_ne_top hL1 β A (A ∪ B) (k := 1) (by norm_num) hv1
  have hTt : tailNum L β A t ≠ ⊤ := ne_top_of_le_ne_top hN2 hT
  set N2 := ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A 2 v
  set N2' := ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β (A ∪ B) 2 v
  set N1 := ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β A 1 v
  set N1' := ∑' v, ENNReal.ofReal (attachWeight L A v) * offMoment L β (A ∪ B) 1 v
  have hRtop : N2' + 2 * t * N1 + tailNum L β A t ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hN2', ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) ht) hN1⟩, hTt⟩
  have hreal := ENNReal.toReal_mono hRtop hmain
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hN2', ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) ht) hN1⟩) hTt,
    ENNReal.toReal_add hN2' (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ht) hN1),
    ENNReal.toReal_add hN2 (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ht) hN1'),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  have ht2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have htr : t.toReal = b * zetaReal L β := ENNReal.toReal_ofReal (mul_nonneg hb hζ.le)
  rw [ht2, htr] at hreal
  have hnum2 := contactLossNum_eq hL1 β A B (k := 2) (by norm_num) hv2
  have hnum1 := contactLossNum_eq hL1 β A B (k := 1) (by norm_num) hv1
  have hden : 0 < flowG L β * chiReal L β * A.card := by positivity
  have hρ : (tailNum L β A t / ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β * A.card)).toReal
      = (tailNum L β A t).toReal / (flowG L β * chiReal L β * zetaReal L β * A.card) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
  rw [hρ]
  unfold contactLoss
  rw [hnum2, hnum1]
  simp only [pow_one, pow_zero, mul_one, Nat.add_one_sub_one, show 2 - 1 = 1 from rfl]
  set Dn := flowG L β * chiReal L β * (A.card : ℝ) with hDn
  have e1 : flowG L β * chiReal L β * zetaReal L β * (A.card : ℝ) = Dn * zetaReal L β := by
    rw [hDn]; ring
  rw [e1]
  exact real_step _ _ _ _ _ _ _ _ hζ hden hreal

theorem rho_le {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) {b Zc : ℝ} (hb : 0 < b)
    (Q : ℕ) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hζ : 0 < zetaReal L β)
    (hV : volumeMoment L β (Q + 2) =
      ENNReal.ofReal (Zc * (chiReal L β * zetaReal L β ^ (Q + 1)))) :
    tailNum L β A (ENNReal.ofReal (b * zetaReal L β)) /
        ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β * A.card) ≤
      ENNReal.ofReal (Zc * (b⁻¹) ^ Q / flowG L β) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : tailNum L β ∅ (ENNReal.ofReal (b * zetaReal L β)) = 0 := by
      unfold tailNum
      simp [attachWeight]
    rw [this]; simp
  have hbζ : 0 < b * zetaReal L β := mul_pos hb hζ
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have ht0 : ENNReal.ofReal (b * zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hbζ).ne'
  have h1 := tailNum_le hL1 β A ht0 ENNReal.ofReal_ne_top Q
  rw [hV, ← ENNReal.ofReal_inv_of_pos hbζ] at h1
  have hY : 0 < flowG L β * chiReal L β * zetaReal L β * A.card := by positivity
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_pow (inv_nonneg.2 hbζ.le), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hY]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [inv_pow, mul_pow, pow_succ]
  field_simp
  rw [one_div, inv_pow]
  field_simp

theorem volumeBiased_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + G A) = volumeBiased L β F + volumeBiased L β G := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ,
    ← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun _ => by ring

theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := mul_le_mul_left h _
      _ = y ^ 2 := (sq y).symm
      _ ≤ _ := le_add_self
  · calc x * y ≤ x * x := mul_le_mul_right h _
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

/-- `D₁ ≤ G⁻¹` from the deletion-loss attachment bound with `m = 1`. -/
theorem attachRate_one_le {L : ℕ} {β : ℝ≥0} {Cl : ℝ} (hCl : 0 < Cl) (hG : 0 < flowG L β)
    (h : ∀ A B : Finset Site, A.Nonempty → Disjoint A B →
      0 ≤ contactLossNum L β 1 A B ∧ 0 ≤ contactLoss L β 1 A B ∧
      contactLoss L β 1 A B ≤ Cl * attachRate L β 1 A ∧
      Cl * attachRate L β 1 A ≤ Cl / flowG L β) (K : Set Site) :
    ENNReal.ofReal (finLift (attachRate L β 1) K) ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
  unfold finLift
  split_ifs with hK
  · refine ENNReal.ofReal_le_ofReal ?_
    rcases hK.toFinset.eq_empty_or_nonempty with he | hne
    · rw [he]
      simp [attachRate]
      positivity
    · have := (h _ ∅ hne (Finset.disjoint_empty_right _)).2.2.2
      exact (mul_le_mul_iff_right₀ hCl).1 (this.trans_eq (by ring))
  · simp

theorem budget (d G cg P : ℝ) (Q : ℕ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hcg : 0 < cg)
    (hG : cg * d ^ (0.287 : ℝ) ≤ G) (hQ : 10000 * (P + 1) ≤ Q) :
    ((d ^ (-(1 / 10000) : ℝ))⁻¹) ^ Q * (G⁻¹) ^ 3 ≤ cg⁻¹ ^ 3 * d ^ P := by
  have hd287 : 0 < d ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hd0 _
  have hGpos : 0 < G := lt_of_lt_of_le (mul_pos hcg hd287) hG
  have h1 : ((d ^ (-(1 / 10000) : ℝ))⁻¹) ^ Q = d ^ ((Q : ℝ) / 10000) := by
    rw [← Real.rpow_neg hd0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    congr 1; ring
  have h2 : (G⁻¹) ^ 3 ≤ (cg * d ^ (0.287 : ℝ))⁻¹ ^ 3 := by
    gcongr
  have h3 : (cg * d ^ (0.287 : ℝ))⁻¹ ^ 3 = cg⁻¹ ^ 3 * d ^ (-(0.861) : ℝ) := by
    have e : (d ^ (-(0.287) : ℝ)) ^ 3 = d ^ (-(0.861) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
    rw [mul_inv, mul_pow, ← Real.rpow_neg hd0.le, e]
  have h4 : d ^ ((Q : ℝ) / 10000) * d ^ (-(0.861) : ℝ) ≤ d ^ P := by
    rw [← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_ge hd0 hd1 ?_
    have : (10000 * (P + 1) : ℝ) / 10000 ≤ (Q : ℝ) / 10000 := by gcongr
    linarith
  rw [h1]
  calc _ ≤ d ^ ((Q : ℝ) / 10000) * (cg⁻¹ ^ 3 * d ^ (-(0.861) : ℝ)) := by
        rw [← h3]; gcongr
    _ = cg⁻¹ ^ 3 * (d ^ ((Q : ℝ) / 10000) * d ^ (-(0.861) : ℝ)) := by ring
    _ ≤ _ := by gcongr

theorem pair_sum_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hD : ∀ K : Set Site, ENNReal.ofReal (finLift (attachRate L β 1) K) ≤
      ENNReal.ofReal (flowG L β)⁻¹) (φ ψ : Set Site → ℝ≥0∞)
    (hψ : ∀ (z : Site) (K : Set Site), ψ ((· + z) '' K) = ψ K) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {Cφ Cψ : ℝ≥0∞} (h1 : volumeBiased L β φ ≤ Cφ) (h2 : volumeBiased L β ψ ≤ Cψ) :
    pairNum L β (fun A C => c * (φ A + ψ C)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      c * (ENNReal.ofReal (flowG L β)⁻¹ * (Cφ + Cψ)) := by
  have e : pairNum L β (fun A C => c * (φ A + ψ C)) =
      c * (pairNum L β (fun A _ => φ A) + pairNum L β (fun _ C => ψ C)) := by
    rw [← pairNum_add hβ (fun A _ => φ A) (fun _ C => ψ C)]
    exact pairNum_const_mul hc (fun A C => φ A + ψ C)
  rw [e, mul_div_assoc, ENNReal.add_div]
  refine mul_le_mul_right ?_ c
  calc _ ≤ ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β φ +
        ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β ψ :=
        add_le_add (pair_left_le hL1 hβ hD φ) (pair_right_le hL1 hβ hD ψ hψ)
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_right (add_le_add h1 h2) _

theorem Z_shift_inv (ζ : ℝ) (k : ℕ) (z : Site) (K : Set Site) :
    (((((· + z) '' K).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ k) =
      (((K.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ k) := by
  rw [(add_left_injective z).encard_image]

theorem hmean_of {L : ℕ} (hL1 : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 := by
  obtain ⟨-, -, -, h, -, -⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL1 hb
  exact h

theorem exists_start {L : ℕ} (hL1 : 1 ≤ L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = s := by
  have bij := Auxiliary2967.chi_bijection_from_mean hL1 fun b hb => hmean_of hL1 hb
  have hmem : s ∈ flowTime L '' {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L} :=
    bij.2.2 ▸ (show s ∈ Set.Ici (0 : ℝ) from hs)
  obtain ⟨x, hx, hxs⟩ := hmem
  refine ⟨x.toNNReal, ?_, ?_⟩
  · exact hx.2
  · rwa [Real.coe_toNNReal x hx.1]

theorem ofReal_prod3 {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ENNReal.ofReal x * ENNReal.ofReal y * (ENNReal.ofReal z * (ENNReal.ofReal w + ENNReal.ofReal w)) =
      ENNReal.ofReal (x * y * (z * (w + w))) := by
  rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_mul hx,
    ← ENNReal.ofReal_mul (mul_nonneg hx hy)]

theorem ofReal_prod4 {x y z w v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    ENNReal.ofReal x * ENNReal.ofReal y * ENNReal.ofReal z *
      (ENNReal.ofReal v * ((ENNReal.ofReal w + ENNReal.ofReal w) +
        (ENNReal.ofReal w + ENNReal.ofReal w))) =
      ENNReal.ofReal (x * y * z * (v * ((w + w) + (w + w)))) := by
  rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_add (add_nonneg hw hw) (add_nonneg hw hw),
    ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (mul_nonneg hx hy),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hx hy) hz)]

theorem markov_pt (x y : ℝ≥0∞) (i j Q : ℕ) {b : ℝ} (hb : 0 < b)
    (h : ENNReal.ofReal b < x ∨ ENNReal.ofReal b < y) :
    x ^ i * y ^ j ≤ ENNReal.ofReal ((b⁻¹) ^ Q) *
      ((x ^ (2 * (i + Q)) + x ^ (2 * i)) + (y ^ (2 * j) + y ^ (2 * (j + Q)))) := by
  have hu : ∀ w : ℝ≥0∞, ENNReal.ofReal b < w → 1 ≤ ENNReal.ofReal (b⁻¹) * w := by
    intro w hw
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (b⁻¹) * ENNReal.ofReal b := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hb.le), inv_mul_cancel₀ hb.ne',
            ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right hw.le _
  rw [ENNReal.ofReal_pow (inv_nonneg.2 hb.le)]
  set u := ENNReal.ofReal (b⁻¹) with hudef
  rcases h with hx | hy
  · have h1 : 1 ≤ (u * x) ^ Q := one_le_pow₀ (hu x hx)
    have h2 := mul_le_sq_add_sq (x ^ (Q + i)) (y ^ j)
    rw [← pow_mul, ← pow_mul, show (Q + i) * 2 = 2 * (i + Q) by ring,
      show j * 2 = 2 * j by ring] at h2
    calc x ^ i * y ^ j = 1 * (x ^ i * y ^ j) := (one_mul _).symm
      _ ≤ (u * x) ^ Q * (x ^ i * y ^ j) := mul_le_mul_left h1 _
      _ = u ^ Q * (x ^ (Q + i) * y ^ j) := by rw [mul_pow]; ring
      _ ≤ u ^ Q * (x ^ (2 * (i + Q)) + y ^ (2 * j)) := mul_le_mul_right h2 _
      _ ≤ _ := mul_le_mul_right (add_le_add le_self_add le_self_add) _
  · have h1 : 1 ≤ (u * y) ^ Q := one_le_pow₀ (hu y hy)
    have h2 := mul_le_sq_add_sq (x ^ i) (y ^ (Q + j))
    rw [← pow_mul, ← pow_mul, show (Q + j) * 2 = 2 * (j + Q) by ring,
      show i * 2 = 2 * i by ring] at h2
    calc x ^ i * y ^ j = 1 * (x ^ i * y ^ j) := (one_mul _).symm
      _ ≤ (u * y) ^ Q * (x ^ i * y ^ j) := mul_le_mul_left h1 _
      _ = u ^ Q * (x ^ i * y ^ (Q + j)) := by rw [mul_pow]; ring
      _ ≤ u ^ Q * (x ^ (2 * i) + y ^ (2 * (j + Q))) := mul_le_mul_right h2 _
      _ ≤ _ := mul_le_mul_right (add_le_add le_add_self le_add_self) _

theorem disjoint_of_clusters {ω : Bond → Bool} {C : Set Site} (hC : C ∈ clusters ω)
    (hne : C ≠ cluster ω 0) : Disjoint (cluster ω 0) C := by
  obtain ⟨y, rfl⟩ := hC
  refine Set.disjoint_left.2 fun x hx0 hxy => hne ?_
  rw [← cluster_eq_of_mem hxy, cluster_eq_of_mem hx0]

theorem loss_pt {L : ℕ} {β : ℝ≥0} {m : ℕ} {Cl : ℝ}
    (hdel : ∀ A B : Finset Site, A.Nonempty → Disjoint A B →
      0 ≤ contactLossNum L β m A B ∧ 0 ≤ contactLoss L β m A B ∧
      contactLoss L β m A B ≤ Cl * attachRate L β m A ∧
      Cl * attachRate L β m A ≤ Cl / flowG L β)
    {A C : Set Site} (hAne : A.Nonempty) (hdisj : Disjoint A C) :
    finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A ≤
      ENNReal.ofReal (Cl / flowG L β) := by
  by_cases hA : A.Finite
  · by_cases hC : C.Finite
    · simp only [finLift, hA, hC, dite_true]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hdel hA.toFinset hC.toFinset (hA.toFinset_nonempty.2 hAne)
        ((Set.Finite.disjoint_toFinset).2 hdisj)
      exact this.2.2.1.trans this.2.2.2
    · simp [finLift, hA, hC]
  · simp [finLift, hA]

end Auxiliary415

end Z6

end
