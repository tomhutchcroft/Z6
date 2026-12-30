module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-!
# Truncating the pair contact loss on volume marks

ana:pair-forcing
sec:contacts cyc:all-power-tail
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6
namespace Auxiliary282

/-- The pair bracket `E` of the statement, with an arbitrary normalisation `d`. -/
noncomputable def pairE (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) / d

theorem measurable_mergeRate (L : ℕ) :
    Measurable fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2 := by
  have h : (fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2) =
      fun p => ∑' a : Fin 6 → ℤ, ∑' b : Fin 6 → ℤ,
        if a ∈ p.1 then (if b ∈ p.2 then ENNReal.ofReal (interaction L (b - a)) else 0) else 0 := by
    funext p
    unfold mergeRate
    rw [tsum_subtype p.1 fun a => ∑' b : p.2, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ p.1
    · simp only [Set.indicator_apply, ha, ↓reduceIte]
      rw [tsum_subtype p.2 fun b => ENNReal.ofReal (interaction L (b - a))]
      simp [Set.indicator_apply]
    · simp [ha]
  rw [h]
  refine Measurable.tsum fun a => Measurable.tsum fun b => ?_
  refine Measurable.ite ((measurableSet_mem a).preimage measurable_fst) ?_ measurable_const
  exact Measurable.ite ((measurableSet_mem b).preimage measurable_snd) measurable_const
    measurable_const

/-- The shape measure of the pair bracket: for every measurable `f` of the three marks
`(Z_A, Z_C, Y)`, `∫ f dν` is the pair bracket of `f`. -/
theorem exists_shape_measure {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ζ gc : ℝ) (d : ℝ≥0∞) :
    ∃ ν : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞), ∀ f : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable f →
      ∫⁻ s, f s ∂ν = pairE L β d (fun A C => f ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
        (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ, mergeRate L A C / ENNReal.ofReal gc)) := by
  classical
  let sb : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ := fun b ω =>
    (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      ((cluster ω b).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      mergeRate L (cluster ω 0) (cluster ω b) / ENNReal.ofReal gc)
  let wb : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun b ω =>
    if b ∈ cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω b)
  have hmr : ∀ b, Measurable fun ω : Bond → Bool => mergeRate L (cluster ω 0) (cluster ω b) :=
    fun b => (measurable_mergeRate L).comp
      ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster b))
  have hsb : ∀ b, Measurable (sb b) := fun b =>
    (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).div_const _).prodMk
      (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)).div_const _).prodMk
        ((hmr b).div_const _)))
  have hwb : ∀ b, Measurable (wb b) := fun b =>
    Measurable.ite (measurableSet_mem_cluster b) measurable_const (hmr b)
  refine ⟨d⁻¹ • Measure.sum fun b => (percolationMeasure L β).withDensity (wb b) |>.map (sb b),
    ?_⟩
  intro f hf
  rw [lintegral_smul_measure, lintegral_sum_measure]
  have h1 : ∀ b, ∫⁻ s, f s ∂((percolationMeasure L β).withDensity (wb b)).map (sb b) =
      ∫⁻ ω, wb b ω * f (sb b ω) ∂percolationMeasure L β := by
    intro b
    rw [lintegral_map hf (hsb b)]
    exact lintegral_withDensity_eq_lintegral_mul _ (hwb b) (hf.comp (hsb b))
  simp_rw [h1]
  unfold pairE rootBracket
  rw [ENNReal.div_eq_inv_mul, smul_eq_mul]
  congr 1
  rw [← lintegral_tsum (f := fun b ω => wb b ω * f (sb b ω))
    fun b => ((hwb b).mul (hf.comp (hsb b))).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hne0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 := by
    have h0 : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
    have : (cluster ω 0).encard ≠ 0 := Set.encard_ne_zero.mpr h0
    exact_mod_cast this
  have hnetop : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := by
    have : (cluster ω 0).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (hω 0)
    exact_mod_cast this
  have hiff : ∀ b, cluster ω b = cluster ω 0 ↔ b ∈ cluster ω 0 := fun b =>
    ⟨fun h => h ▸ mem_cluster_self ω b, fun h => cluster_eq_of_mem h⟩
  have hconst : ∀ (C : Set (Fin 6 → ℤ)) (X : ℝ≥0∞),
      ∑' _b : C, X = (C.encard : ℝ≥0∞) * X := by
    intro C X
    simp [mul_comm]
  have key : (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C *
        f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
          mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) =
      ((cluster ω 0).encard : ℝ≥0∞) * ∑' b, wb b ω * f (sb b ω) := by
    calc _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          ((cluster ω 0).encard : ℝ≥0∞) * ∑' _b : (C : Set (Fin 6 → ℤ)),
            (mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) := by
          refine tsum_congr fun C => ?_
          rw [hconst]
          ring
      _ = ((cluster ω 0).encard : ℝ≥0∞) * ∑' C : {C : Set (Fin 6 → ℤ) //
            C ∈ clusters ω ∧ C ≠ cluster ω 0}, ∑' _b : (C : Set (Fin 6 → ℤ)),
            (mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) := by
          rw [ENNReal.tsum_mul_left]
      _ = _ := by
          rw [Auxiliary59.weighted_cluster_partition ω (cluster ω 0) (fun _ C =>
            mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc))]
          congr 1
          refine tsum_congr fun b => ?_
          by_cases hb : b ∈ cluster ω 0
          · simp [wb, hb, (hiff b).mpr hb]
          · simp [wb, hb, mt (hiff b).mp hb]
            rfl
  rw [key, ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

theorem ell_eq_ofReal {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (k : ℕ) (hk : k ≠ 0) (hfin : volumeMoment L β k < ⊤) :
    ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A k x - offMoment L β (A ∪ C) k x) =
      ENNReal.ofReal (contactLossNum L β k A C) := by
  have hnn : ∀ v, 0 ≤ attachWeight L A v *
      ((offMoment L β A k v).toReal - (offMoment L β (A ∪ C) k v).toReal) := fun v =>
    mul_nonneg (Auxiliary227.attachWeight_nonneg L A v) (by
      rw [sub_nonneg]
      exact ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A k v).ne
        (Auxiliary227.offMoment_anti Finset.subset_union_left k v))
  have hbound : ∑' v : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A v) * offMoment L β A k v ≠ ⊤ := by
    have h1 : ∑' v : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A v) * offMoment L β A k v =
        attachMoment L β A k := by
      unfold attachMoment
      symm
      refine tsum_subtype_eq_of_support_subset
        (f := fun v : Fin 6 → ℤ => ENNReal.ofReal (attachWeight L A v) * offMoment L β A k v)
        (s := {x : Fin 6 → ℤ | x ∉ A}) ?_
      intro v hv
      by_contra hvA
      rw [Set.mem_ofPred_eq, not_not] at hvA
      apply hv
      simp [offMoment_of_mem L β hvA hk]
    rw [h1]
    exact ((Auxiliary49.attachMoment_le hL β A k).trans_lt
      (ENNReal.mul_lt_top (by simp) hfin)).ne
  have hs : Summable fun v => attachWeight L A v *
      ((offMoment L β A k v).toReal - (offMoment L β (A ∪ C) k v).toReal) := by
    have h2 := ENNReal.summable_toReal
      (f := fun v : Fin 6 → ℤ => ENNReal.ofReal (attachWeight L A v) * offMoment L β A k v) hbound
    have h3 : Summable fun v => attachWeight L A v * (offMoment L β A k v).toReal :=
      h2.congr fun v => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary227.attachWeight_nonneg L A v)]
    refine Summable.of_nonneg_of_le hnn (fun v => ?_) h3
    have h4 : 0 ≤ (offMoment L β (A ∪ C) k v).toReal := ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) (Auxiliary227.attachWeight_nonneg L A v)
  rw [contactLossNum, ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine tsum_congr fun v => ?_
  rw [ENNReal.ofReal_mul (Auxiliary227.attachWeight_nonneg L A v),
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ A k v).ne,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (A ∪ C) k v).ne]

theorem volumeMoment_toReal_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (volumeMoment L β m).toReal = chiReal L β * zetaReal L β ^ (m - 1) := by
  rcases hm with rfl | rfl
  · rw [volumeMoment_one, ← chiReal_coe]; simp
  · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]; simp

/-- Pointwise bound of the normalised contact loss on a seed and a disjoint cluster. -/
theorem loss_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ) (hm : m = 1 ∨ m = 2) (Cr : ℝ) (hCr : 0 ≤ Cr)
    (hrow : ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
      contactLoss L β m A B ≤ Cr / flowG L β)
    (A C : Set (Fin 6 → ℤ)) (hA : A.Nonempty) (hdis : Disjoint A C) :
    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
        (offMoment L β A' m x - offMoment L β (A' ∪ C') m x)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A ≤
      ENNReal.ofReal Cr * ENNReal.ofReal (flowG L β)⁻¹ := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  by_cases hAf : A.Finite
  · by_cases hCf : C.Finite
    · have hm0 : m ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
      obtain ⟨Af, rfl⟩ : ∃ Af : Finset (Fin 6 → ℤ), A = (Af : Set (Fin 6 → ℤ)) :=
        ⟨hAf.toFinset, hAf.coe_toFinset.symm⟩
      obtain ⟨Cf, rfl⟩ : ∃ Cf : Finset (Fin 6 → ℤ), C = (Cf : Set (Fin 6 → ℤ)) :=
        ⟨hCf.toFinset, hCf.coe_toFinset.symm⟩
      rw [finLift_coe, finLift_coe]
      have hdis' : Disjoint Af Cf := Finset.disjoint_coe.mp hdis
      have hne : Af.Nonempty := by simpa using hA
      rw [ell_eq_ofReal hL hβ Af Cf m hm0 (volumeMoment_lt_top hβ m)]
      have hvm := volumeMoment_toReal_eq hβ m hm
      have hχ := chiReal_pos hβ'
      have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
      have hcard : (0 : ℝ) < Af.card := by exact_mod_cast hne.card_pos
      have hden : 0 < flowG L β * (volumeMoment L β m).toReal * Af.card := by
        rw [hvm]; positivity
      rw [← ENNReal.ofReal_div_of_pos hden]
      have h2 : contactLossNum L β m Af Cf /
          (flowG L β * (volumeMoment L β m).toReal * Af.card) = contactLoss L β m Af Cf := by
        unfold contactLoss
        rw [hvm]
        congr 1
        ring
      rw [h2, ← ENNReal.ofReal_mul hCr, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (hrow Af Cf hne hdis')
    · obtain ⟨Af, rfl⟩ : ∃ Af : Finset (Fin 6 → ℤ), A = (Af : Set (Fin 6 → ℤ)) :=
        ⟨hAf.toFinset, hAf.coe_toFinset.symm⟩
      rw [finLift_coe]
      simp [finLift, hCf]
  · simp [finLift, hAf]

theorem pairE_mono_on {L : ℕ} {β : ℝ≥0} {d : ℝ≥0∞}
    {f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hfg : ∀ (ω : Bond → Bool) (C : Set (Fin 6 → ℤ)), C ∈ clusters ω → C ≠ cluster ω 0 →
      f (cluster ω 0) C ≤ g (cluster ω 0) C) : pairE L β d f ≤ pairE L β d g := by
  unfold pairE rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun C => ?_) _) _
  exact mul_le_mul_right (hfg ω C.1 C.2.1 C.2.2) _

theorem pairE_const_mul {L : ℕ} {β : ℝ≥0} {d : ℝ≥0∞} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairE L β d (fun A C => c * f A C) = c * pairE L β d f := by
  unfold pairE rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 2
  funext ω
  have h1 : ∀ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * (c * f (cluster ω 0) C) =
      c * (((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * f (cluster ω 0) C) := fun C => by ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, mul_div_assoc]

theorem flowG_pos_stopped {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) : 0 < flowG L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hb12, -⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs hT
  have hx : (0 : ℝ) < β := by linarith
  obtain ⟨-, hδ, -, hp⟩ := H.1
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL]
  obtain ⟨hg, -⟩ := hp (β : ℝ) hx.le hβ' hs' hT
  have hl := flowLambda_pos hL hx hβ'
  have h2 : gRate L β < 0 := by
    have : gRate L β / flowLambda L β < 0 := by
      have := (abs_le.mp hg).2
      norm_num at hδ
      linarith
    simpa using (div_lt_iff₀ hl).mp this
  refine (flowG_nonneg hβ').lt_of_ne' ?_
  intro hz
  unfold gRate at h2
  rw [timeDeriv_eq _ hx.le hβ', hz] at h2
  simp at h2

theorem rpow_aux {lam : ℝ} (hlam : 0 < lam) (ρ : ℝ) (i j : ℕ) :
    (lam ^ (-ρ)) ^ i * (lam ^ (-ρ)) ^ j = lam ^ (-ρ * ((i : ℝ) + j)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
    ← Real.rpow_add hlam]
  congr 1
  ring

theorem pair_disjoint (ω : Bond → Bool) (C : Set (Fin 6 → ℤ)) (hC : C ∈ clusters ω)
    (hne : C ≠ cluster ω 0) : Disjoint (cluster ω 0) C := by
  obtain ⟨x, rfl⟩ := hC
  refine Set.disjoint_left.mpr fun y hy0 hyx => ?_
  exact hne ((cluster_eq_of_mem hyx).symm.trans (cluster_eq_of_mem hy0))

theorem le_xi_left (a b y : ℝ≥0∞) : a ≤ 1 + a + b + y :=
  calc a ≤ 1 + a := le_add_self
    _ ≤ 1 + a + b := le_self_add
    _ ≤ 1 + a + b + y := le_self_add

theorem le_xi_mid (a b y : ℝ≥0∞) : b ≤ 1 + a + b + y :=
  le_trans le_add_self le_self_add

theorem xi_bound (a b y : ℝ≥0∞) (i j : ℕ) :
    a ^ i * b ^ j * y ≤ (1 + a + b + y) ^ ((i : ℝ) + j + 1) := by
  have hq : ((i : ℝ) + j + 1) = ((i + j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hq, ENNReal.rpow_natCast, pow_succ, pow_add]
  have ha : a ≤ 1 + a + b + y := by
    calc a ≤ 1 + a := le_add_self
      _ ≤ 1 + a + b := le_self_add
      _ ≤ 1 + a + b + y := le_self_add
  have hb : b ≤ 1 + a + b + y := le_trans le_add_self le_self_add
  have hy : y ≤ 1 + a + b + y := le_add_self
  gcongr

end Auxiliary282

theorem truncate_pair_contact_loss_volume_marks_of_inputs
    (h_attachment_row_marginal_and_loss_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
          ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
            (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
              (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
            (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
              (∫⁻ p, f (p.2 k) ∂μ) =
                marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
            (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                    if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                      Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                    else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (i j : ℕ) (ρ P : ℝ) (hρ : 0 < ρ) (hP : 0 < P)
    (hcost : ρ * (i + j : ℝ) < ((1 / 250 : ℝ) / 8) / 8)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            let good := fun A B => Z A ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧
              Z B ≤ ENNReal.ofReal (lam ^ (-ρ))
            let F := fun A B => mark i j A B * Y A B * loss m A B
            E (fun A B => if good A B then F A B else 0) ≤
              ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) * E (fun A B => Y A B * loss m A B) ∧
            E (fun A B => if good A B then 0 else F A B) ≤ ENNReal.ofReal (C * lam ^ P) := by
  obtain ⟨Cr, hCr, Hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, Hr⟩ := Hrow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C', hC', Lt, Ht⟩ := h_pivotal_pair_all_power_tail 0 ((i : ℝ) + j + 1) P ρ 0 1
    (by positivity) hP hρ le_rfl zero_le_one (Or.inl rfl) δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨Cr * C', by positivity, max (max Lr Lt) 1, ?_⟩
  intro L hL T hist β hβ hs hT
  have hLr : Lr ≤ L := by omega
  have hLt : Lt ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hrow := (Hr L hLr T hist β hβ hs hT).2.2
  have htail := Ht L hLt T hist β hβ hs hT
  obtain ⟨hb12, -⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hβ hs hT
  obtain ⟨hχpos, hlampos, -, -⟩ := Auxiliary269.stopped_facts hL1 hβ hb12
  have hGpos := Auxiliary282.flowG_pos_stopped hL1 hist hβ hs hT
  intro Site G χ ζ lam E Y Z ell loss mark m hm good F
  refine ⟨?_, ?_⟩
  · show Auxiliary282.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B => if good A B then F A B else 0) ≤
      ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) *
        Auxiliary282.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B => Y A B * loss m A B)
    rw [← Auxiliary282.pairE_const_mul _ ENNReal.ofReal_ne_top]
    refine Auxiliary282.pairE_mono_on fun ω C hC hne => ?_
    by_cases hg : good (cluster ω 0) C
    · have hF : F (cluster ω 0) C = (Z (cluster ω 0) ^ i * Z C ^ j) * (Y (cluster ω 0) C *
          loss m (cluster ω 0) C) := by
        show Z (cluster ω 0) ^ i * Z C ^ j * Y (cluster ω 0) C * loss m (cluster ω 0) C = _
        ring
      have hbd : Z (cluster ω 0) ^ i * Z C ^ j ≤ ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) := by
        rw [← Auxiliary282.rpow_aux hlampos ρ i j, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        have h1 : Z (cluster ω 0) ^ i ≤ ENNReal.ofReal (lam ^ (-ρ)) ^ i := by
          gcongr; exact hg.1
        have h2 : Z C ^ j ≤ ENNReal.ofReal (lam ^ (-ρ)) ^ j := by
          gcongr; exact hg.2
        exact mul_le_mul' h1 h2
      simp only [hg, ↓reduceIte]
      rw [hF]
      gcongr
    · simp only [hg, ↓reduceIte]
      exact bot_le
  · obtain ⟨ν, hν⟩ := Auxiliary282.exists_shape_measure hβ ζ (G * χ) (ENNReal.ofReal (G * χ ^ 2))
    let φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) :=
      fun s => (s, fun k => Fin.elim0 k)
    have hφ : Measurable φ := measurable_id.prodMk measurable_const
    let hfun : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun s =>
      if ENNReal.ofReal (lam ^ (-ρ)) < 1 + s.1 + s.2.1 + s.2.2 then
        (1 + s.1 + s.2.1 + s.2.2) ^ ((i : ℝ) + j + 1) * s.2.2 ^ (0 : ℝ) *
          ENNReal.ofReal (G⁻¹ ^ (1 : ℝ))
      else 0
    have hXi : Measurable fun s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => 1 + s.1 + s.2.1 + s.2.2 :=
      by fun_prop
    have hfun_meas : Measurable hfun :=
      Measurable.ite (measurableSet_lt measurable_const hXi)
        (((hXi.pow_const _).mul ((measurable_snd.comp measurable_snd).pow_const _)).mul
          measurable_const) measurable_const
    have hint := htail (ν.map φ)
      (by
        intro f hf
        exact (lintegral_map (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) => f p.1)
          (hf.comp measurable_fst) hφ).trans (hν f hf))
      (fun k => Fin.elim0 k)
    have hint2 : ∫⁻ s, hfun s ∂ν ≤ ENNReal.ofReal (C' * lam ^ P) := by
      rw [← lintegral_map (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) => hfun p.1)
        (hfun_meas.comp measurable_fst) hφ]
      refine le_of_eq_of_le ?_ hint
      refine lintegral_congr fun p => ?_
      simp [hfun]
      rfl
    rw [hν hfun hfun_meas] at hint2
    show Auxiliary282.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B => if good A B then 0 else F A B) ≤
      ENNReal.ofReal (Cr * C' * lam ^ P)
    calc _ ≤ Auxiliary282.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B => ENNReal.ofReal Cr *
          hfun ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ, (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
            mergeRate L A B / ENNReal.ofReal (G * χ))) := by
          refine Auxiliary282.pairE_mono_on fun ω C hC hne => ?_
          by_cases hg : good (cluster ω 0) C
          · simp only [hg, ↓reduceIte]
            exact bot_le
          · simp only [hg, ↓reduceIte]
            have hg' : ¬ (Z (cluster ω 0) ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧
                Z C ≤ ENNReal.ofReal (lam ^ (-ρ))) := hg
            have hdis := Auxiliary282.pair_disjoint ω C hC hne
            have hAne : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
            have hloss : loss m (cluster ω 0) C ≤ ENNReal.ofReal Cr * ENNReal.ofReal G⁻¹ :=
              Auxiliary282.loss_le hL1 hβ hGpos m hm Cr hCr.le
                (fun A B hA hd => (hrow A B m hA hd hm).2.2) (cluster ω 0) C hAne hdis
            have hXi : ENNReal.ofReal (lam ^ (-ρ)) < 1 + Z (cluster ω 0) + Z C +
                Y (cluster ω 0) C := by
              rw [not_and_or, not_le, not_le] at hg'
              rcases hg' with h | h
              · exact lt_of_lt_of_le h (Auxiliary282.le_xi_left _ _ _)
              · exact lt_of_lt_of_le h (Auxiliary282.le_xi_mid _ _ _)
            have hF : F (cluster ω 0) C = Z (cluster ω 0) ^ i * Z C ^ j *
                Y (cluster ω 0) C * loss m (cluster ω 0) C := rfl
            rw [hF]
            calc _ ≤ (Z (cluster ω 0) ^ i * Z C ^ j * Y (cluster ω 0) C) *
                  (ENNReal.ofReal Cr * ENNReal.ofReal G⁻¹) := mul_le_mul_right hloss _
              _ = ENNReal.ofReal Cr * ((Z (cluster ω 0) ^ i * Z C ^ j * Y (cluster ω 0) C) *
                  ENNReal.ofReal G⁻¹) := by ring
              _ ≤ ENNReal.ofReal Cr * ((1 + Z (cluster ω 0) + Z C + Y (cluster ω 0) C) ^
                  ((i : ℝ) + j + 1) * ENNReal.ofReal G⁻¹) := by
                  gcongr
                  exact Auxiliary282.xi_bound _ _ _ i j
              _ = _ := by
                  have hXi' : ENNReal.ofReal (lam ^ (-ρ)) <
                      1 + ((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                        (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                        mergeRate L (cluster ω 0) C / ENNReal.ofReal (G * χ) := hXi
                  simp only [hfun, hXi', ↓reduceIte, ENNReal.rpow_zero, mul_one, Real.rpow_one]
                  rfl
      _ = ENNReal.ofReal Cr * Auxiliary282.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B =>
          hfun ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ, (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
            mergeRate L A B / ENNReal.ofReal (G * χ))) :=
          Auxiliary282.pairE_const_mul _ ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal Cr * ENNReal.ofReal (C' * lam ^ P) := mul_le_mul_right hint2 _
      _ = ENNReal.ofReal (Cr * C' * lam ^ P) := by
          rw [← ENNReal.ofReal_mul hCr.le]
          ring_nf

end Z6

end
