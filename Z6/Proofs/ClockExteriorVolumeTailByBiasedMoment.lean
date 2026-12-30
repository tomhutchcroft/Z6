module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Foundations.Brackets
import Z6.Bridge.Critical
import Z6.Bridge.Law
import PercLib.Analysis.SpreadOutWalk.Defs

/-!
# Volume tail of the exterior clock measure by the biased moment

Conditional on the increasing cap split (only used for the positivity and nonnegativity facts it
records), the tail measure of the split is bounded pointwise by `a (a - Λζ) ≤ a^(J+2) (Λζ)^(-J)`;
the two contact weights sum to at most one each, the off-cluster moments are bounded by the full
moments, and the seed masses sum to `χ`.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise

namespace Z6

namespace Auxiliary702

private theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

/-- Pointwise estimate of the tail function. -/
theorem htail_le (J : ℕ) (Λ ζ : ℝ) (hΛ : 1 ≤ Λ) (hζ : 0 < ζ) (a : ℝ≥0∞) :
    a * (a - ENNReal.ofReal (Λ * ζ)) ≤ (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ * a ^ (J + 2) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hc0 : ENNReal.ofReal (Λ * ζ) ≠ 0 := by
    simpa using mul_pos hΛ0 hζ
  have hcJ0 : ENNReal.ofReal (Λ * ζ) ^ J ≠ 0 := pow_ne_zero _ hc0
  have hcJt : ENNReal.ofReal (Λ * ζ) ^ J ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  by_cases h : a ≤ ENNReal.ofReal (Λ * ζ)
  · rw [tsub_eq_zero_of_le h, mul_zero]; exact bot_le
  · rw [not_le] at h
    have h1 : ENNReal.ofReal (Λ * ζ) ^ J * (a * (a - ENNReal.ofReal (Λ * ζ))) ≤ a ^ (J + 2) := by
      calc ENNReal.ofReal (Λ * ζ) ^ J * (a * (a - ENNReal.ofReal (Λ * ζ)))
          ≤ a ^ J * (a * a) := by
            gcongr
            exact tsub_le_self
        _ = a ^ (J + 2) := by ring
    calc a * (a - ENNReal.ofReal (Λ * ζ))
        = (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ *
          (ENNReal.ofReal (Λ * ζ) ^ J * (a * (a - ENNReal.ofReal (Λ * ζ)))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcJ0 hcJt, one_mul]
      _ ≤ _ := by gcongr

private theorem sum_integrals_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private theorem series_integrals_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ≥0∞) :
    ∑' i, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑' i, f i ω ∂μ := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_integrals_le μ s f).trans
    (lintegral_mono fun ω => sum_le_tsum s)

private theorem clock_mass_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N, F18.seedClockMass L β F E b c N ≤
      percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
        (1 / (F.card : ℝ≥0∞)) := by
  classical
  let μ := percolationMeasure L β
  let S := TreeWitnesses.toBonds F.sym2
  let f (E : Finset Bond) (N : ℕ) (ω : Bond → Bool) : ℝ≥0∞ :=
    finLift (fun K => if K = F ∧ S.filter (fun e => ω e = true) = E ∧ pivotalDist ω b c = N
      then 1 else 0) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)
  refine (Finset.sum_le_sum (s := S.powerset) fun E _ => series_integrals_le μ (f E)).trans ?_
  refine (sum_integrals_le μ S.powerset (fun E ω => ∑' N, f E N ω)).trans ?_
  rw [mul_comm, ← lintegral_indicator_const (measurableSet_cluster_eq 0 _)]
  apply lintegral_mono_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)).exists_finset_coe
  simp only [f, ← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Set.indicator_apply, Set.mem_ofPred_eq, Finset.coe_inj]
  by_cases h : A = F
  · subst A
    rw [Finset.sum_eq_single (S.filter fun e => ω e = true)]
    · rw [tsum_eq_single (pivotalDist ω b c)]
      · simp
      · intro n hn
        simp [Ne.symm hn]
    · intro E _ hE
      simp [Ne.symm hE]
    · exact fun hn => (hn (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).elim
  · simp [h]

/-- Row sums of the interaction. -/
theorem hrow {L : ℕ} (hL : 1 ≤ L) (a : Site) :
    ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
  calc
    _ = ∑' x : Site, ENNReal.ofReal (interaction L x) :=
      (Equiv.subRight a).tsum_eq _
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) hL]
      simp

/-- A uniform bound on the deficits bounds the contact weights. -/
theorem weight_le {L : ℕ} (hL : 1 ≤ L) (U : Finset Site) (b c : Site)
    (d : Site → Site → ℝ) (hd0 : ∀ x y, x ∉ U → y ∉ U → 0 ≤ d x y) (D : ℝ≥0∞)
    (hD : ∀ x y, x ∉ U → y ∉ U → ENNReal.ofReal (d x y) ≤ D) :
    ENNReal.ofReal (F18.contactSum L U b c d) ≤ D := by
  have hJ : ∀ (x y : {x : Site // x ∉ U}), 0 ≤ interaction L (x.val - b) *
      interaction L (y.val - c) :=
    fun x y => mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hnn : ∀ (x y : {x : Site // x ∉ U}),
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) * d x.val y.val :=
    fun x y => mul_nonneg (hJ x y) (hd0 _ _ x.2 y.2)
  have hsub : ∀ a : Site, ∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (interaction L (x.val - a)) ≤ 1 :=
    fun a => (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Site => x ∉ U))
      (fun x => ENNReal.ofReal (interaction L (x - a)))).trans (hrow hL a).le
  unfold F18.contactSum
  refine (ofReal_tsum_le_tsum_ofReal _ fun x => tsum_nonneg fun y => hnn x y).trans ?_
  calc ∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (∑' y : {y : Site // y ∉ U},
        interaction L (x.val - b) * interaction L (y.val - c) * d x.val y.val)
      ≤ ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
        ENNReal.ofReal (interaction L (x.val - b)) * ENNReal.ofReal (interaction L (y.val - c)) * D := by
        refine tsum_le_tsum fun x => ?_
        refine (ofReal_tsum_le_tsum_ofReal _ fun y => hnn x y).trans ?_
        refine tsum_le_tsum fun y => ?_
        rw [ENNReal.ofReal_mul (hJ x y), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
        gcongr
        exact hD _ _ x.2 y.2
    _ = (∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (interaction L (x.val - b))) *
        (∑' y : {y : Site // y ∉ U}, ENNReal.ofReal (interaction L (y.val - c))) * D := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ 1 * 1 * D := by gcongr <;> exact hsub _
    _ = D := by simp

/-- Total mass of a seed/contact measure with uniformly bounded deficits. -/
theorem seed_total {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : Finset Site → Site → Site → ℝ)
    (hd0 : ∀ U x y, x ∉ U → y ∉ U → 0 ≤ d U x y) (D : ℝ≥0∞)
    (hD : ∀ U x y, x ∉ U → y ∉ U → ENNReal.ofReal (d U x y) ≤ D)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≤ 1) :
    ∫⁻ N, φ N ∂(F18.seedClockSum L β fun U _ b c N =>
        ENNReal.ofReal (F18.contactSum L U b c (d U)) • Measure.dirac N) ≤
      D * susceptibility L β := by
  classical
  unfold F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  have hχ : D * susceptibility L β = ∑' F : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} * (F.card : ℝ≥0∞) * D := by
    have h := lintegral_comp_cluster_eq_tsum hβ (fun A => (A.encard : ℝ≥0∞))
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h
    rw [mul_comm, susceptibility, h, ← ENNReal.tsum_mul_right]
  rw [hχ]
  refine tsum_le_tsum fun F => ?_
  have hatom : ∀ (E : Finset Bond) (b c : Site),
      ∑' N, F18.seedClockMass L β F E b c N * (ENNReal.ofReal (F18.contactSum L F b c (d F)) * φ N)
        ≤ (∑' N, F18.seedClockMass L β F E b c N) * D := by
    intro E b c
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun N => ?_
    calc F18.seedClockMass L β F E b c N * (ENNReal.ofReal (F18.contactSum L F b c (d F)) * φ N)
        ≤ F18.seedClockMass L β F E b c N * (D * 1) := by
          gcongr
          · exact weight_le hL F b c (d F) (hd0 F) D (hD F)
          · exact hφ N
      _ = _ := by rw [mul_one]
  calc ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N, F18.seedClockMass L β F E b c N * (ENNReal.ofReal (F18.contactSum L F b c (d F)) * φ N)
      ≤ ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        (∑' N, F18.seedClockMass L β F E b c N) * D :=
        Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          hatom E b c
    _ = ∑ b ∈ F, ∑ c ∈ F, (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
        ∑' N, F18.seedClockMass L β F E b c N) * D := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ b ∈ F, ∑ c ∈ F, (percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
        (1 / (F.card : ℝ≥0∞))) * D :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
          gcongr; exact clock_mass_le hβ F b c
    _ = (F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞) *
        ((percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
        (1 / (F.card : ℝ≥0∞))) * D)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos F.card with h0 | hpos
        · simp [h0]
        · have hne : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
          have hnt : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have e : (F.card : ℝ≥0∞) * (1 / (F.card : ℝ≥0∞)) = 1 := by
            rw [one_div, ENNReal.mul_inv_cancel hne hnt]
          calc (F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞) *
              ((percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
              (1 / (F.card : ℝ≥0∞))) * D))
              = percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} * (F.card : ℝ≥0∞) *
                ((F.card : ℝ≥0∞) * (1 / (F.card : ℝ≥0∞))) * D := by ring
            _ ≤ _ := by rw [e, mul_one]

/-- Bound of the real deficit of the tail function by the first off-moment and the full
moment of order `J + 2`. -/
theorem deficit_bound {L : ℕ} {β : ℝ≥0} (J : ℕ) (Λ ζ : ℝ) (hΛ : 1 ≤ Λ) (hζ : 0 < ζ)
    (U : Finset Site) (x y : Site) (hx : x ∉ U) (hy : y ∉ U) (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal ((offMoment L β U 1 x).toReal *
        (∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - ENNReal.ofReal (Λ * ζ)))
          (((clusterOff U ω y).encard : ℝ≥0∞)) ∂percolationMeasure L β).toReal - R) ≤
      susceptibility L β *
        ((ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ * volumeMoment L β (J + 2)) := by
  have hc0 : ENNReal.ofReal (Λ * ζ) ≠ 0 := by
    simpa using mul_pos (lt_of_lt_of_le one_pos hΛ) hζ
  have hinv : (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ ≠ ⊤ := by
    rw [Ne, ENNReal.inv_eq_top]
    exact pow_ne_zero _ hc0
  have hH : (∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - ENNReal.ofReal (Λ * ζ)))
          (((clusterOff U ω y).encard : ℝ≥0∞)) ∂percolationMeasure L β) ≤
      (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ * volumeMoment L β (J + 2) := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ *
          ((clusterOff U ω y).encard : ℝ≥0∞) ^ (J + 2) ∂percolationMeasure L β :=
          lintegral_mono fun ω => htail_le J Λ ζ hΛ hζ _
      _ = (ENNReal.ofReal (Λ * ζ) ^ J)⁻¹ * offMoment L β U (J + 2) y := by
          rw [lintegral_const_mul' _ _ hinv]; rfl
      _ ≤ _ := by gcongr; exact Auxiliary49.offMoment_le_volumeMoment L β U (J + 2) y hy
  have h1 : ENNReal.ofReal ((offMoment L β U 1 x).toReal *
        (∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - ENNReal.ofReal (Λ * ζ)))
          (((clusterOff U ω y).encard : ℝ≥0∞)) ∂percolationMeasure L β).toReal - R) ≤
      offMoment L β U 1 x * (∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - ENNReal.ofReal (Λ * ζ)))
          (((clusterOff U ω y).encard : ℝ≥0∞)) ∂percolationMeasure L β) := by
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ hR)).trans ?_
    rw [← ENNReal.toReal_mul]
    exact ENNReal.ofReal_toReal_le
  refine h1.trans ?_
  gcongr
  exact Auxiliary49.offMoment_one_le_susceptibility L β U x hx

/-- The moment of order `J + 2` is `ζ^(J+1) χ` times the biased moment of `Z^(J+1)`. -/
theorem volumeMoment_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (J : ℕ) :
    volumeMoment L β (J + 2) = ENNReal.ofReal (zetaReal L β ^ (J + 1)) * susceptibility L β *
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (J + 1))) := by
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  unfold volumeBiased
  rw [mul_comm _ (susceptibility L β), mul_assoc, ← mul_assoc _ _ (_ / _)]
  rw [mul_comm (susceptibility L β), mul_assoc, ENNReal.mul_div_cancel hχ0 hχt] 
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold volumeMoment
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  have hr : ((cluster ω 0).encard : ℝ≥0∞) = ENNReal.ofReal (((cluster ω 0).encard : ℝ≥0∞).toReal) :=
    (ENNReal.ofReal_toReal hω).symm
  set r := ((cluster ω 0).encard : ℝ≥0∞).toReal with hrdef
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  simp only [normalizedVolume]
  rw [← hrdef, hr, ← ENNReal.ofReal_pow hr0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hζ' := hζ.ne'
  rw [div_pow]
  field_simp
  ring

end Auxiliary702

/-- The unnormalized tail measure keeps the original seed clock. -/
theorem clock_exterior_volume_tail_by_biased_moment_of_inputs
    (h_clock_exterior_volume_increasing_cap_split :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ : ℝ, 1 ≤ Λ →
        let ζ := zetaReal L β
        let capSize := ENNReal.ofReal (Λ * ζ)
        let hcap (a : ℝ≥0∞) := a * min a capSize
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let cap (A : Finset Site) (_ _ : Site) :=
          Real.toNNReal (min (normalizedVolume L β A) Λ / Λ)
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        Monotone hcap ∧ Monotone htail ∧
        (∀ a : ℕ, (a : ℝ≥0∞) ^ 2 = hcap a + htail a) ∧
        (∀ (U : Finset Site) (x y : Site), x ∉ U → y ∉ U →
          offMoment L β U 1 x < ⊤ ∧
          (∀ h ∈ [hcap, htail],
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            0 ≤ deficit h U x y)) ∧
        clockMuK L β = μ hcap + μ htail ∧
        (∀ φ : ℕ → ℝ≥0∞,
          (∫⁻ N, φ N ∂μ hcap) / ENNReal.ofReal (cycleUnitU L β 2 * ζ) ≤
            ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure)) ∧
        (∀ A : Finset Site, let Z := normalizedVolume L β A
          Λ * (Z ^ 2 * min Z Λ / Λ) ≤ Z ^ 3) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 3)) ≤
          ENNReal.ofReal C)
    (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let capSize := ENNReal.ofReal (Λ * zetaReal L β)
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let moment := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (J + 1)))
        0 < zetaReal L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < flowG L β ∧ 0 < flowLambda L β ∧
        moment < ⊤ ∧
        (∫⁻ N, φ N ∂μ htail) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
          moment / ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) := by
  obtain ⟨C, hC, L₁, hL₁⟩ := h_clock_exterior_volume_increasing_cap_split δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨max L₁ 1, fun L hL T hE hS β hβ hs hT Λ φ hΛ hφ => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hsplit := hL₁ L (le_trans (le_max_left _ _) hL) T hE hS β hβ hs hT Λ hΛ
  obtain ⟨hζ, hU, -, -, -, hdef, -⟩ := hsplit
  intro capSize htail volume deficit μ moment
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχR := chiReal_pos hβr
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hG0 : 0 ≤ flowG L β := flowG_nonneg hβr
  have hU2 := cycleUnitU_two L β
  have hlam : 0 < flowLambda L β := by
    by_contra! h
    have : cycleUnitU L β 2 ≤ 0 := by
      rw [hU2]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    exact absurd hU this.not_gt
  have hG : 0 < flowG L β := by
    refine lt_of_le_of_ne hG0 fun h0 => ?_
    rw [hU2, ← h0] at hU
    simp at hU
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hmomeq := Auxiliary702.volumeMoment_eq hβ hζ J
  have hMfin : volumeMoment L β (J + 2) < ⊤ := volumeMoment_lt_top hβ _
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hmoment_fin : moment < ⊤ := by
    have hz : ENNReal.ofReal (zetaReal L β ^ (J + 1)) * susceptibility L β ≠ 0 := by
      refine mul_ne_zero ?_ hχ0
      simpa using pow_pos hζ _
    have h1 : ENNReal.ofReal (zetaReal L β ^ (J + 1)) * susceptibility L β * moment ≠ ⊤ := by
      rw [← hmomeq]; exact hMfin.ne
    exact lt_top_iff_ne_top.2 fun h => h1 (by rw [h]; exact ENNReal.mul_top hz)
  refine ⟨hζ, hU, hG, hlam, hmoment_fin, ?_⟩
  -- the tail integral
  have hc0 : ENNReal.ofReal (Λ * zetaReal L β) ≠ 0 := by
    simpa using mul_pos hΛ0 hζ
  have hμ : ∫⁻ N, φ N ∂μ htail ≤ susceptibility L β *
      ((ENNReal.ofReal (Λ * zetaReal L β) ^ J)⁻¹ * volumeMoment L β (J + 2)) *
        susceptibility L β := by
    refine Auxiliary702.seed_total hL1 hβ (deficit htail) ?_ _ ?_ φ hφ
    · intro U x y hx hy
      exact ((hdef U x y hx hy).2 htail (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2.2
    · intro U x y hx hy
      exact Auxiliary702.deficit_bound J Λ (zetaReal L β) hΛ hζ U x y hx hy _ ENNReal.toReal_nonneg
  have hcJ : (ENNReal.ofReal (Λ * zetaReal L β) ^ J)⁻¹ =
      ENNReal.ofReal (((Λ * zetaReal L β) ^ J)⁻¹) := by
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  have hQpos : 0 < Λ ^ J * flowG L β ^ 2 * flowLambda L β := by positivity
  have hQ0 : ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hQpos).ne'
  have hQinv : (ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β))⁻¹ *
      ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) = 1 :=
    ENNReal.inv_mul_cancel hQ0 ENNReal.ofReal_ne_top
  have hRQ : ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) =
      ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) *
        ENNReal.ofReal (chiReal L β ^ 3 * zetaReal L β / Λ ^ J) := by
    rw [← ENNReal.ofReal_mul hQpos.le, hU2]
    congr 1
    have := (pow_pos hΛ0 J).ne'
    field_simp
  have key : ENNReal.ofReal (chiReal L β ^ 3 * zetaReal L β / Λ ^ J) =
      ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (((Λ * zetaReal L β) ^ J)⁻¹) *
        ENNReal.ofReal (zetaReal L β ^ (J + 1)) * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal (chiReal L β) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := (pow_pos hΛ0 J).ne'
    have := (pow_pos hζ J).ne'
    rw [mul_pow]
    field_simp
    ring
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ N, φ N ∂μ htail
      ≤ susceptibility L β *
      ((ENNReal.ofReal (Λ * zetaReal L β) ^ J)⁻¹ * volumeMoment L β (J + 2)) *
        susceptibility L β := hμ
    _ = moment * ENNReal.ofReal (chiReal L β ^ 3 * zetaReal L β / Λ ^ J) := by
        rw [hmomeq, hcJ, hχe, key]
        ring
    _ = moment / ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) *
        ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) := by
        rw [hRQ]
        generalize ENNReal.ofReal (chiReal L β ^ 3 * zetaReal L β / Λ ^ J) = r
        generalize ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β) = Q at hQinv ⊢
        rw [ENNReal.div_eq_inv_mul]
        calc moment * r = moment * (Q⁻¹ * Q) * r := by rw [hQinv, mul_one]
          _ = _ := by ring

end Z6

end
