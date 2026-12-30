module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.CovarianceSign
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Total mass of the unnormalized clock H measure

The total mass of `clockMuH` is the loss `Q`: summing the seed mixing masses over the internal
bond sets and clock values gives the root bracket of the seed indicator, and summing the contact
deficits over the ordered contacts gives the boundary deficit.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary635

theorem measurable_pivotalDist_aux (u v : Site) :
    Measurable fun ω : Bond → Bool => pivotalDist ω u v := Auxiliary107.pivotalDist_measurable u v

theorem interaction_support_finite (L : ℕ) (b : Site) :
    {x : Site | interaction L (x - b) ≠ 0}.Finite := by
  have hfin : ((fun z : Site => z + b) ''
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-(L : ℤ)) L)).Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc _ _).image _
  refine hfin.subset fun x hx => ?_
  refine ⟨x - b, ?_, sub_add_cancel x b⟩
  intro i _
  have h : (x - b ≠ 0 ∧ ∀ j, |(x - b) j| ≤ (L : ℤ)) := by
    by_contra h
    exact hx (by simp only [interaction, h, ite_false])
  exact abs_le.mp (h.2 i)

theorem summable_of_finite_site {F : Finset Site} {s : Set Site} (hs : s.Finite)
    (f : {x : Site // x ∉ F} → ℝ) (hf : ∀ x, f x ≠ 0 → x.val ∈ s) : Summable f := by
  have hfin : (Subtype.val ⁻¹' s : Set {x : Site // x ∉ F}).Finite :=
    hs.preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
  by_contra h
  exact hx (by simpa using hf x h)

/-- The boundary deficit is the sum of the contact deficits over the ordered contacts. -/
theorem boundaryDeficit_eq_sum (L : ℕ) (β : ℝ≥0) (F : Finset Site) :
    boundaryDeficit L β F 1 1 = ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c := by
  classical
  unfold boundaryDeficit clockDeficit F18.contactSum
  let od : Site → Site → ℝ := fun x y => offDeficit L β F 1 1 x y
  change ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
    ∑ b ∈ F, ∑ c ∈ F, ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      interaction L (x.val - b) * interaction L (y.val - c) * od x.val y.val
  let t : Site → Site → Site → Site → ℝ := fun b c x y =>
    interaction L (x - b) * interaction L (y - c) * od x y
  have hpt : ∀ x y : {x : Site // x ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, t b c x.val y.val := by
    intro x y
    simp only [attachWeight, t]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hy : ∀ (b c : Site) (x : {x : Site // x ∉ F}),
      Summable fun y : {y : Site // y ∉ F} => t b c x.val y.val := by
    intro b c x
    refine summable_of_finite_site (interaction_support_finite L c) _ fun y hy => ?_
    by_contra h
    apply hy
    simp [t, show interaction L (y.val - c) = 0 by simpa using h]
  have hx : ∀ (b c : Site),
      Summable fun x : {x : Site // x ∉ F} => ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro b c
    refine summable_of_finite_site (interaction_support_finite L b) _ fun x hx => ?_
    by_contra h
    apply hx
    simp [t, show interaction L (x.val - b) = 0 by simpa using h]
  have hinner : ∀ x : {x : Site // x ∉ F},
      ∑' y : {y : Site // y ∉ F}, attachWeight L F x.val * attachWeight L F y.val *
          od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro x
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hy b c x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => hy b c x]
  simp_rw [hinner]
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hx b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => hx b c]

theorem clockDeficit_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) : 0 ≤ clockDeficit L β F 1 1 b c := by
  unfold clockDeficit F18.contactSum
  refine tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
    (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)) ?_
  exact Auxiliary47.offDeficit_nonneg hβ F _ _ (by simp) (by simp) _ _

theorem boundaryDeficit_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) : 0 ≤ boundaryDeficit L β F 1 1 := by
  rw [boundaryDeficit_eq_sum]
  exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => clockDeficit_nonneg hβ F b c

theorem ofReal_boundaryDeficit {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) :
    ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (clockDeficit L β F 1 1 b c) =
      ENNReal.ofReal (boundaryDeficit L β F 1 1) := by
  rw [boundaryDeficit_eq_sum, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => clockDeficit_nonneg hβ F b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => clockDeficit_nonneg hβ F b c]

/-- The seed indicator integrand of the mixing mass. -/
private noncomputable def seedInd (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ)
    (ω : Bond → Bool) : Set Site → ℝ≥0∞ :=
  finLift fun K => if K = F ∧ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
    pivotalDist ω b c = N then 1 else 0

private theorem measurable_seedInd (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ)
    (A : Finset Site) : Measurable fun ω => seedInd F E b c N ω (A : Set Site) := by
  classical
  have hset : MeasurableSet {ω : Bond → Bool |
      (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
        pivotalDist ω b c = N} := by
    have h2 : MeasurableSet {ω : Bond → Bool | pivotalDist ω b c = N} :=
      (measurable_pivotalDist_aux b c) (measurableSet_singleton N)
    suffices h1 : MeasurableSet {ω : Bond → Bool |
        (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E} from h1.inter h2
    have : {ω : Bond → Bool | (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E} =
        ⋂ e : Bond, {ω : Bond → Bool | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} := by
      ext ω
      simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun e => ?_
    have hs : MeasurableSet {ω : Bond → Bool | ω e = true} :=
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    by_cases h1 : e ∈ TreeWitnesses.toBonds F.sym2 <;> by_cases h2 : e ∈ E
    · have : {ω : Bond → Bool | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} =
          {ω | ω e = true} := by ext ω; simp [h1, h2]
      rw [this]; exact hs
    · have : {ω : Bond → Bool | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} =
          {ω | ω e = true}ᶜ := by ext ω; simp [h1, h2]
      rw [this]; exact hs.compl
    · have : {ω : Bond → Bool | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} =
          ∅ := by ext ω; simp [h1, h2]
      rw [this]; exact MeasurableSet.empty
    · have : {ω : Bond → Bool | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ ω e = true) ↔ e ∈ E} =
          Set.univ := by ext ω; simp [h1, h2]
      rw [this]; exact MeasurableSet.univ
  by_cases hA : A = F
  · have : (fun ω => seedInd F E b c N ω (A : Set Site)) =
        Set.indicator {ω : Bond → Bool |
          (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = E ∧
            pivotalDist ω b c = N} (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp [seedInd, finLift_coe, hA, Set.indicator_apply]
    rw [this]
    exact measurable_const.indicator hset
  · have : (fun ω => seedInd F E b c N ω (A : Set Site)) = fun _ => 0 := by
      funext ω
      simp [seedInd, finLift_coe, hA]
    rw [this]
    exact measurable_const

private theorem sum_seedInd (F : Finset Site) (b c : Site) (ω : Bond → Bool) (K : Set Site) :
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N : ℕ, seedInd F E b c N ω K =
      finLift (fun K => if K = F then (1 : ℝ≥0∞) else 0) K := by
  classical
  unfold seedInd finLift
  by_cases hK : K.Finite
  · simp only [hK, ↓reduceDIte]
    by_cases hKF : hK.toFinset = F
    · simp only [hKF, true_and, ite_true]
      have hmem : (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) ∈
          (TreeWitnesses.toBonds F.sym2).powerset :=
        Finset.mem_powerset.2 (Finset.filter_subset _ _)
      have h1 : ∀ x : Finset Bond, ∑' N : ℕ, (if (TreeWitnesses.toBonds F.sym2).filter
          (fun e => ω e = true) = x then (if N = pivotalDist ω b c then (1 : ℝ≥0∞) else 0) else 0) =
          if (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = x then 1 else 0 := by
        intro x
        by_cases h : (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true) = x
        · simp [h, tsum_ite_eq]
        · simp [h]
      simp only [ite_and, @eq_comm _ (pivotalDist ω b c)]
      simp_rw [h1]
      rw [Finset.sum_ite_eq]; simp only [hmem, ite_true]
    · simp [hKF]
  · simp [hK]

theorem sum_seedClockMass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N : ℕ, F18.seedClockMass L β F E b c N =
      rootBracket L β (fun _ => finLift fun K => if K = F then (1 : ℝ≥0∞) else 0) := by
  have hae : ∀ (E : Finset Bond) (N : ℕ), AEMeasurable (fun ω =>
      seedInd F E b c N ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞))
        (percolationMeasure L β) := by
    intro E N
    simp_rw [div_eq_mul_inv]
    exact (aemeasurable_comp_cluster hβ (measurable_seedInd F E b c N)).mul
      (aemeasurable_comp_cluster' hβ fun K => ((K.encard : ℝ≥0∞))⁻¹)
  unfold F18.seedClockMass rootBracket
  change ∑ E ∈ _, ∑' N : ℕ, ∫⁻ ω, seedInd F E b c N ω (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β = _
  have h1 : ∀ E : Finset Bond, ∑' N : ℕ, ∫⁻ ω, seedInd F E b c N ω (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β =
        ∫⁻ ω, ∑' N : ℕ, seedInd F E b c N ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)
          ∂percolationMeasure L β := fun E => (lintegral_tsum (hae E)).symm
  simp_rw [h1]
  rw [← lintegral_finsetSum' _ fun E _ => AEMeasurable.tsum (hae E)]
  refine lintegral_congr fun ω => ?_
  simp_rw [div_eq_mul_inv]
  simp_rw [ENNReal.tsum_mul_right]
  rw [← Finset.sum_mul, sum_seedInd]

theorem clockMuH_univ {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuH L β Set.univ =
      ∑' F : Finset Site, rootBracket L β (fun _ => finLift fun K => if K = F then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (boundaryDeficit L β F 1 1) := by
  unfold clockMuH clockSeedH F18.seedClockSum
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
  simp only [Measure.sum_apply _ MeasurableSet.univ, _root_.sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  refine tsum_congr fun F => ?_
  simp_rw [ENNReal.tsum_mul_right]
  rw [← ofReal_boundaryDeficit hβ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul, sum_seedClockMass hβ]

theorem rootBracket_seedInd {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) :
    rootBracket L β (fun _ => finLift fun K => if K = F then (1 : ℝ≥0∞) else 0) =
      percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} * ((F.card : ℝ≥0∞))⁻¹ := by
  classical
  unfold rootBracket
  rw [lintegral_comp_cluster_eq_tsum (G := fun K => finLift (fun K : Finset Site =>
    if K = F then (1 : ℝ≥0∞) else 0) K / (K.encard : ℝ≥0∞)) hβ]
  rw [tsum_eq_single F]
  · simp [finLift_coe, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv]
  · intro A hA
    simp [finLift_coe, hA]

theorem clockMuH_univ_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuH L β Set.univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal (boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞)) (cluster ω 0)
        ∂percolationMeasure L β := by
  rw [clockMuH_univ hβ, lintegral_comp_cluster_eq_tsum hβ]
  refine tsum_congr fun F => ?_
  rw [rootBracket_seedInd hβ, finLift_coe, div_eq_mul_inv]
  ring

private theorem finLift_bd_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (K : Set Site) : 0 ≤ finLift (fun A : Finset Site => boundaryDeficit L β A 1 1) K := by
  unfold finLift
  split_ifs
  · exact boundaryDeficit_nonneg hβ _
  · exact le_rfl

private theorem pointwise_G {L : ℕ} {β : ℝ≥0}
    (K : Set Site) (h0 : (0 : Site) ∈ K) :
    finLift (fun A : Finset Site => ENNReal.ofReal (boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞)) K =
      ENNReal.ofReal (finLift (fun A : Finset Site => boundaryDeficit L β A 1 1) K /
        (K.encard : ℝ≥0∞).toReal) := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
    have hcard : 0 < A.card := Finset.card_pos.2 ⟨0, by simpa using h0⟩
    simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    rw [ENNReal.ofReal_div_of_pos (by simpa using hcard)]
    simp
  · simp [finLift, hK]

theorem clockMuH_univ_eq_ofReal_lossQ {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A : Finset Site => boundaryDeficit L β A 1 1)
      (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β)) :
    clockMuH L β Set.univ = ENNReal.ofReal (lossQ L β) := by
  unfold lossQ clusterAverageReal
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω => div_nonneg (finLift_bd_nonneg hβ _) ENNReal.toReal_nonneg),
    clockMuH_univ_eq hβ]
  refine lintegral_congr fun ω => pointwise_G _ ?_
  exact mem_cluster_self ω 0

end Auxiliary635

end Z6

end
