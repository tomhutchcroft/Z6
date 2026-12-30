module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Defs.Sec2
import Z6.Assembly.AttachmentNormalization
import Z6.Foundations.Rerooting
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.ExteriorSameEndDeletionIdentity
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import all Z6.Proofs.SecondAttachmentHTermBound

/-! # Second attachment variance: estimates for the damped differential inequality -/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit

/-- Cauchy-Schwarz under the volume-biased law. -/
private theorem ssae_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun K => F K * G K) ≤
      volumeBiased L β (fun K => F K ^ 2) ^ (1 / 2 : ℝ) *
        volumeBiased L β (fun K => G K ^ 2) ^ (1 / 2 : ℝ) := by
  let μ := (susceptibility L β)⁻¹ • percolationMeasure L β
  let a : (Bond → Bool) → ℝ≥0∞ := fun ω => ((cluster ω 0).encard : ℝ≥0∞)
  let s : (Bond → Bool) → ℝ≥0∞ := fun ω => a ω ^ (1 / 2 : ℝ)
  have hvb (H : Set (Fin 6 → ℤ) → ℝ≥0∞) :
      volumeBiased L β H = ∫⁻ ω, a ω * H (cluster ω 0) ∂μ := by
    rw [lintegral_smul_measure, volumeBiased, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hs : ∀ ω, s ω * s ω = a ω := fun ω => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hs2 (H : Set (Fin 6 → ℤ) → ℝ≥0∞) (ω : Bond → Bool) :
      (s ω * H (cluster ω 0)) ^ (2 : ℝ) = a ω * H (cluster ω 0) ^ 2 := by
    rw [ENNReal.rpow_two, mul_pow, sq (s ω), hs]
  have hm : AEMeasurable s μ :=
    (measurable_encard_cluster.pow_const _).aemeasurable
  have hF : AEMeasurable (fun ω => F (cluster ω 0)) μ :=
    (aemeasurable_comp_cluster' hβ F).smul_measure _
  have hG : AEMeasurable (fun ω => G (cluster ω 0)) μ :=
    (aemeasurable_comp_cluster' hβ G).smul_measure _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hm.mul hF) (hm.mul hG)
  simp only [hs2, Pi.mul_apply] at h
  rw [hvb, hvb, hvb]
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun ω => ?_
  rw [← hs ω]
  ring

private theorem ssae_vb_mono {L : ℕ} {β : ℝ≥0} {F G : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ K, F K ≤ G K) : volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => mul_le_mul' le_rfl (h _)) _

private theorem ssae_vb_const {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) : volumeBiased L β (fun _ => c) ≤ c := by
  unfold volumeBiased
  rw [lintegral_mul_const _ measurable_encard_cluster, mul_comm, mul_div_assoc]
  have h1 : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) /
        susceptibility L β = 1 :=
      ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
        (susceptibility_lt_top hβ).ne
  rw [susceptibility] at h1 ⊢
  rw [h1, mul_one]

private theorem ssae_real_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) :
    volumeBiasedReal L β f ≤ (volumeBiased L β (fun K => ENNReal.ofReal |f K|)).toReal := by
  unfold volumeBiasedReal volumeBiased
  rw [ENNReal.toReal_div, ← chiReal_coe]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simpa using (hω 0).encard_lt_top.ne)]

private theorem ssae_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℝ) (F G : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ K, ENNReal.ofReal |f K| ≤ F K) (hg : ∀ K, ENNReal.ofReal |g K| ≤ G K)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : volumeBiased L β (fun K => F K ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal x)
    (hG : volumeBiased L β (fun K => G K ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal y) :
    volumeBiasedReal L β (fun K => f K * g K) ≤ x * y := by
  refine (ssae_real_le hβ _).trans ?_
  have h : volumeBiased L β (fun K => ENNReal.ofReal |f K * g K|) ≤ ENNReal.ofReal (x * y) := by
    refine (ssae_vb_mono fun K => ?_).trans ((ssae_cs hβ F G).trans ?_)
    · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul' (hf K) (hg K)
    · rw [ENNReal.ofReal_mul hx]
      exact mul_le_mul' hF hG
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hx hy) h

/-- `η₂ = Ê |n₂|²`. -/
private theorem ssae_eta2 (L : ℕ) (β : ℝ≥0) :
    volumeBiased L β (fun K => ENNReal.ofReal |finLift (centredD2 L β) K| ^ 2) = eta2 L β := by
  unfold eta2
  congr 1
  funext K
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  unfold finLift
  split_ifs <;> simp

/-- `η₁ = Ê |n₁|²`, from the mean `Ê D₁ = 1`. -/
private theorem ssae_eta1 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun K => ENNReal.ofReal |finLift (fun A => attachRate L β 1 A - 1) K| ^ 2) =
      eta1 L β := by
  have hm := (attachment_normalization hL hβ).2.2.2.1
  unfold eta1
  rw [hm]
  congr 1
  funext K
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  unfold finLift
  split_ifs <;> simp

private theorem ssae_eta1_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : eta1 L β < ⊤ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  rw [← ssae_eta1 hL hβ]
  refine lt_of_le_of_lt ((ssae_vb_mono (fun K => ?_)).trans
    (ssae_vb_const hβ (ENNReal.ofReal ((1 + (flowG L β)⁻¹) ^ 2)))) ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_pow (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
  unfold finLift
  split_ifs with h
  · have h1 := Auxiliary49.attachRate_one_le_inv_flowG hL hβ hG h.toFinset
    have h0 : 0 ≤ attachRate L β 1 h.toFinset := by
      unfold attachRate
      exact div_nonneg ENNReal.toReal_nonneg (by positivity)
    rw [abs_le]
    constructor <;> linarith [inv_pos.mpr hG]
  · simp only [abs_zero]
    positivity

/-- The exterior loss is the real contact loss on disjoint sets. -/
private theorem ssae_loss_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)) =
      ENNReal.ofReal (contactLossNum L β m A C) := by
  obtain ⟨_, hlt, _, heq, _⟩ := exterior_deletion_loss_nonneg hL hβ A C hAC m hm
  rw [contactLossNum, ← heq, ENNReal.ofReal_toReal hlt.ne]

/-- The three exterior loss rows are dominated by the row of `h_row`, times `|A|`. -/
private theorem ssae_rows_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) :
    let ℓ' := fun m (A C : Finset (Fin 6 → ℤ)) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (ℓ' 2 A) C) A +
      2 * Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (fun B => ℓ' 2 B A) C) A +
      2 * Auxiliary913.exterior L β (fun A C => mergeRate L A C *
        finLift (fun B => (B.card : ℝ≥0∞) * ℓ' 1 B A) C) A ≤
    ∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
      finLift (fun C =>
        ENNReal.ofReal (contactLossNum L β 2 A C) +
        2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
        2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
      ∂percolationMeasure L β := by
  intro ℓ'
  unfold Auxiliary913.exterior
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  refine (add_le_add (le_lintegral_add _ _) le_rfl).trans ((le_lintegral_add _ _).trans ?_)
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun C => ?_
  by_cases hc : (C : Set (Fin 6 → ℤ)).Finite
  · obtain ⟨B, hB⟩ := hc.exists_finset_coe
    have hd : Disjoint A B := by
      have := Auxiliary57.clustersOff_disjoint_seed A ω C.2
      rw [← hB] at this
      exact Finset.disjoint_coe.mp this.symm
    rw [← hB]
    dsimp only [ℓ']
    rw [finLift_coe, finLift_coe, finLift_coe, finLift_coe, ssae_loss_eq hL hβ A B hd 2 (by norm_num), ssae_loss_eq hL hβ B A hd.symm 2 (by norm_num),
      ssae_loss_eq hL hβ B A hd.symm 1 le_rfl]
    apply le_of_eq
    ring
  · simp [finLift, hc]

private theorem ssae_linear_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ' := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ' m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let X := Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (ℓ' 2 A) C)
    let Y := Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (fun B => ℓ' 2 B A) C)
    let U := Auxiliary913.exterior L β (fun A C => mergeRate L A C *
      finLift (fun B => (B.card : ℝ≥0∞) * ℓ' 1 B A) C)
    ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
        (2 * Auxiliary913.mass L β X + 4 * Auxiliary913.mass L β Y + 4 * Auxiliary913.mass L β U) =
      ENNReal.ofReal (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) *
        (2 * near + 4 * far + 4 * far₁) := by
  intro Site n₂ Z E ℓ' loss near far far₁ X Y U
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hk := Auxiliary913.scale_pos hL hβ
  have hZ (C : Finset Site) : Z C = (C.card : ℝ) / zetaReal L β := by
    rw [show Z = normalizedVolume L β from rfl, normalizedVolume,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  have hz (m : ℕ) (A C : Set Site) (h : ¬ A.Finite ∨ ¬ C.Finite) : loss m A C = 0 :=
    Auxiliary276.finLift2_zero (fun a b => ℓ' m a b /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card)) A C h
  have hi (m : ℕ) (z : Site) (A C : Set Site) :
      loss m ((· + z) '' A) ((· + z) '' C) = loss m A C :=
    Auxiliary276.finLift2_image (fun a b => ℓ' m a b /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card))
      (fun a b z => Auxiliary276.loss_image_finset L β m _ a b z) z A C
  have hn (z : Site) (A : Set Site) : n₂ ((· + z) '' A) = n₂ A :=
    Auxiliary913.centred_image L β z A
  dsimp only [near, far, far₁, E]
  refine Auxiliary913.normalize hg hχ hk ?_ ?_ ?_
  · -- The same-end identity replaces the first loss by a squared rate and volume.
    let V (A : Finset Site) (C : Set Site) := mergeRate L A C ^ 2 * (C.encard : ℝ≥0∞) ^ 2
    have hx : X = Auxiliary913.exterior L β V := funext fun A =>
      (exterior_same_end_deletion_identity hβ A 2 (by decide)).2
    rw [hx]
    let f (A C : Set Site) := ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))
    refine Auxiliary913.scaled_rows hβ f f rfl ?_ V ?_
    · intro A C hc
      simp [f, Z, normalizedVolume, Set.encard_eq_top hc]
    intro A C _
    dsimp only [V, f, n₂]
    rw [hZ, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    have h := Auxiliary913.scale_weight (c := C.card) (t := (C.card : ℝ) / zetaReal L β)
      (a := (C.card : ℝ) ^ 2) (n := |centredD2 L β A|) (mergeRate L A C)
      (mergeRate L A C) hk (by positivity) (mul_pos hg hχ) (by
        rw [volumeSecondMoment_toReal_eq hβ]
        field_simp)
    rw [h, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    ring
  · -- Exchange the endpoints in the second-moment loss.
    let f (A C : Set Site) := ENNReal.ofReal |n₂ C| * loss 2 A C
    have hs := Auxiliary276.lintegral_Rrow_swap L β f
      (fun z A C => by dsimp only [f]; rw [hn, hi])
      (fun A C h => by simp only [f, hz 2 A C h, mul_zero])
    refine Auxiliary913.scaled_rows hβ f _ hs (fun A C hc => by simp [f, hz 2 C A (.inl hc)]) _ ?_
    intro A C hc
    have hpos : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
    dsimp only [f, n₂, loss]
    rw [finLift_coe, finLift_coe, finLift_coe, finLift_coe, volumeMoment_two]
    simpa only [one_mul, ENNReal.ofReal_one] using
      Auxiliary913.scale_weight (c := C.card) (t := 1) (a := 1) (n := |centredD2 L β A|)
        (mergeRate L A C) (ℓ' 2 C A) hk zero_le_one (mul_pos hk hpos) (by ring)
  · -- The first-moment loss has an additional normalized volume.
    let f (A C : Set Site) := ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C
    have hs := Auxiliary276.lintegral_Rrow_swap L β f
      (fun z A C => by
        dsimp only [f, Z, normalizedVolume]
        rw [hn, hi, (add_left_injective z).encard_image])
      (fun A C h => by simp only [f, hz 1 A C h, mul_zero])
    refine Auxiliary913.scaled_rows hβ f _ hs (fun A C hc => by simp [f, hz 1 C A (.inl hc)]) _ ?_
    intro A C hc
    have hpos : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
    dsimp only [f, n₂, loss]
    rw [hZ, finLift_coe, finLift_coe, finLift_coe, finLift_coe, volumeMoment_one,
      ← chiReal_coe]
    simpa only [ENNReal.ofReal_natCast] using
      Auxiliary913.scale_weight (c := C.card) (t := (C.card : ℝ) / zetaReal L β) (a := (C.card : ℝ))
        (n := |centredD2 L β A|) (mergeRate L A C) (ℓ' 1 C A) hk (by positivity)
        (mul_pos (mul_pos hg hχ) hpos) (by
          rw [volumeSecondMoment_toReal_eq hβ]
          field_simp)

private theorem ssae_cluster_ne_empty (L : ℕ) (β : ℝ≥0) :
    percolationMeasure L β {ω | cluster ω 0 = ((∅ : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))} =
      0 := by
  have h : {ω | cluster ω 0 = ((∅ : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h0 := mem_cluster_self ω 0
    rw [show cluster ω 0 = _ from hω] at h0
    simp at h0
  rw [h, measure_empty]

/-- The weighted exterior rows are bounded by `χ Ê[|n₂| row]`. -/
private theorem ssae_mass_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let ℓ' := fun m (A C : Finset (Fin 6 → ℤ)) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let X := Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (ℓ' 2 A) C)
    let Y := Auxiliary913.exterior L β (fun A C => mergeRate L A C * finLift (fun B => ℓ' 2 B A) C)
    let U := Auxiliary913.exterior L β (fun A C => mergeRate L A C *
      finLift (fun B => (B.card : ℝ≥0∞) * ℓ' 1 B A) C)
    let row := finLift fun A : Finset (Fin 6 → ℤ) =>
      (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
        finLift (fun C =>
          ENNReal.ofReal (contactLossNum L β 2 A C) +
          2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
          2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
        ∂percolationMeasure L β) / A.card
    Auxiliary913.mass L β X + 2 * Auxiliary913.mass L β Y + 2 * Auxiliary913.mass L β U ≤
      susceptibility L β *
        volumeBiased L β (fun K => ENNReal.ofReal |finLift (centredD2 L β) K| * row K) := by
  intro ℓ' X Y U row
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [volumeBiased, ENNReal.mul_div_cancel hχ0 (susceptibility_lt_top hβ).ne,
    lintegral_comp_cluster_eq_tsum hβ (fun K => (K.encard : ℝ≥0∞) *
      (ENNReal.ofReal |finLift (centredD2 L β) K| * row K))]
  unfold Auxiliary913.mass
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  by_cases hA : A = ∅
  · subst hA
    rw [ssae_cluster_ne_empty]
    simp
  have hc : (A.card : ℝ≥0∞) ≠ 0 := by
    simpa using Finset.nonempty_iff_ne_empty.mpr hA |>.card_pos.ne'
  have hr := ssae_rows_le hL hβ A
  dsimp only at hr
  dsimp only [row]
  rw [finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    mul_left_comm (A.card : ℝ≥0∞), ENNReal.mul_div_cancel hc (by simp)]
  calc _ = percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        (ENNReal.ofReal |centredD2 L β A| * (X A + 2 * Y A + 2 * U A)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hr)

/-- Real form of a weighted bound of three finite terms. -/
private theorem ssae_toReal3 {x y z : ℝ≥0∞} (hx : x < ⊤) (hy : y < ⊤) (hz : z < ⊤)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (h : ENNReal.ofReal s * (2 * x + 4 * y + 4 * z) ≤ ENNReal.ofReal t) :
    2 * x.toReal + 4 * y.toReal + 4 * z.toReal ≤ t / s := by
  have hfin : 2 * x + 4 * y + 4 * z ≠ ⊤ := by
    simp [ENNReal.add_eq_top, ENNReal.mul_eq_top, hx.ne, hy.ne, hz.ne]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal ht] at h2
  rw [le_div_iff₀ hs]
  have he : (2 * x + 4 * y + 4 * z).toReal = 2 * x.toReal + 4 * y.toReal + 4 * z.toReal := by
    rw [ENNReal.toReal_add (by simp [ENNReal.add_eq_top, ENNReal.mul_eq_top, hx.ne, hy.ne])
      (by simp [ENNReal.mul_eq_top, hz.ne]),
      ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, hx.ne]) (by simp [ENNReal.mul_eq_top, hy.ne])]
    simp [ENNReal.toReal_mul]
  linarith [he ▸ h2]

private theorem ssae_sqrt_eq {x : ℝ≥0∞} (hx : x < ⊤) :
    x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x.toReal) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hx.ne]

/-- The linear loss terms `near`, `far`, `far₁` through the row bound. -/
private theorem ssae_linear {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ} (hB : 0 ≤ B) :
    let Site := Fin 6 → ℤ
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let row := finLift fun A : Finset Site =>
      (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
        finLift (fun C =>
          ENNReal.ofReal (contactLossNum L β 2 A C) +
          2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
          2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
        ∂percolationMeasure L β) / A.card
    (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B →
    eta2 L β < ⊤ → near < ⊤ → far < ⊤ → far₁ < ⊤ →
    2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal ≤
      2 * (flowG L β * (volumeSecondMoment L β).toReal) * chiReal L β *
        (Real.sqrt (eta2 L β).toReal * B) /
        (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) := by
  intro Site n₂ Z E ℓ loss near far far₁ row hrow he hn hf hf₁
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb
  have hk := Auxiliary913.scale_pos hL hβ
  have key := ssae_linear_eq hL hβ
  have hm := ssae_mass_le hL hβ
  have hcs := ssae_cs hβ (fun K => ENNReal.ofReal |n₂ K|) row
  dsimp only at key hm hcs
  rw [ssae_eta2, ssae_sqrt_eq he] at hcs
  have hs : 0 < flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2 := by
    have hm2 : 0 < (volumeSecondMoment L β).toReal := pos_of_mul_pos_right hk hg.le
    positivity
  refine ssae_toReal3 hn hf hf₁ hs (by positivity) ?_
  rw [← key]
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  calc _ = 2 * ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
        (Auxiliary913.mass L β _ + 2 * Auxiliary913.mass L β _ + 2 * Auxiliary913.mass L β _) := by ring
    _ ≤ 2 * ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
        (susceptibility L β * (ENNReal.ofReal (Real.sqrt (eta2 L β).toReal) *
          ENNReal.ofReal B)) :=
      mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' le_rfl hrow))))
    _ = _ := by
      rw [hχe]
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ENNReal.ofReal_ofNat 2]
      ring

private theorem ssae_disjoint_cluster {ω : Bond → Bool} {B : Set (Fin 6 → ℤ)}
    (hB : B ∈ clusters ω) (hne : B ≠ cluster ω 0) : Disjoint (cluster ω 0) B := by
  obtain ⟨x, rfl⟩ := hB
  rw [Set.disjoint_left]
  intro y hy hy'
  apply hne
  rw [← cluster_eq_of_mem hy', cluster_eq_of_mem hy]

private theorem ssae_alg (W : ℝ≥0∞) {p a c x d : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hc : 0 < c)
    (hx : 0 ≤ x) (hd : 0 < d) :
    ENNReal.ofReal p * (ENNReal.ofReal a * ENNReal.ofReal c * W *
      (ENNReal.ofReal a / ENNReal.ofReal c * (ENNReal.ofReal x / ENNReal.ofReal d) ^ 2)) =
      W * ENNReal.ofReal (p * a * c * (a / c * (x / d) ^ 2)) := by
  rw [← ENNReal.ofReal_div_of_pos hc, ← ENNReal.ofReal_div_of_pos hd,
    ← ENNReal.ofReal_pow (div_nonneg hx hd.le)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ring

/-- The pointwise squared-loss comparison. -/
private theorem ssae_sq_point {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Set (Fin 6 → ℤ)) (hd : Disjoint A C)
    (hA : A.Nonempty) (hC : C.Nonempty) :
    let ℓ := fun m (A C : Finset (Fin 6 → ℤ)) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    ENNReal.ofReal ((flowG L β * (volumeMoment L β 2).toReal) ^ 2) *
        ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C *
          ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞) * loss 2 A C ^ 2)) ≤
      mergeRate L A C * finLift (fun A' => finLift (fun B' =>
        ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) C) A := by
  intro ℓ loss
  by_cases hAf : A.Finite
  swap
  · have : loss 2 A C = 0 := by simp [loss, finLift, hAf]
    simp [this]
  by_cases hCf : C.Finite
  swap
  · have : loss 2 A C = 0 := by simp [loss, finLift, hCf]
    simp [this]
  obtain ⟨A', rfl⟩ := hAf.exists_finset_coe
  obtain ⟨C', rfl⟩ := hCf.exists_finset_coe
  have hd' : Disjoint A' C' := Finset.disjoint_coe.mp hd
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hm : 0 < (volumeMoment L β 2).toReal := by
    rw [volumeMoment_two]
    exact pos_of_mul_pos_right (Auxiliary913.scale_pos hL hβ) hg.le
  have ha : 0 < (A'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hA)
  have hc : 0 < (C'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hC)
  obtain ⟨_, _, _, hex, _⟩ := exterior_deletion_loss_nonneg hL hβ A' C' hd' 2 (by norm_num)
  obtain ⟨_, _, _, hey, _⟩ := exterior_deletion_loss_nonneg hL hβ C' A' hd'.symm 2 (by norm_num)
  have hx0 : 0 ≤ contactLossNum L β 2 A' C' := by
    rw [contactLossNum, ← hex]; exact ENNReal.toReal_nonneg
  have hy0 : 0 ≤ contactLossNum L β 2 C' A' := by
    rw [contactLossNum, ← hey]; exact ENNReal.toReal_nonneg
  have hlx := ssae_loss_eq hL hβ A' C' hd' 2 (by norm_num)
  simp only [loss, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  dsimp only [ℓ]
  rw [hlx, ← ENNReal.ofReal_natCast A'.card, ← ENNReal.ofReal_natCast C'.card,
    ssae_alg _ (sq_nonneg _) ha hc hx0 (by positivity),
    ← ENNReal.ofReal_pow (add_nonneg hx0 hy0)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have he : (flowG L β * (volumeMoment L β 2).toReal) ^ 2 * (A'.card : ℝ) * C'.card *
      (A'.card / C'.card * (contactLossNum L β 2 A' C' /
        (flowG L β * (volumeMoment L β 2).toReal * A'.card)) ^ 2) =
      contactLossNum L β 2 A' C' ^ 2 := by
    field_simp
  rw [he]
  nlinarith

/-- The squared merger loss term `sq` through the squared loss of `h_squared`. -/
private theorem ssae_sq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
        finLift (fun A' => finLift (fun B' =>
          ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
    ENNReal.ofReal (flowG L β ^ 3 * (volumeMoment L β 2).toReal ^ 2 * chiReal L β ^ 2) * sq ≤
      2 * squaredLoss := by
  intro Site E ℓ loss sq squaredLoss
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb
  have hd : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsplit : ENNReal.ofReal (flowG L β ^ 3 * (volumeMoment L β 2).toReal ^ 2 *
      chiReal L β ^ 2) = ENNReal.ofReal ((flowG L β * (volumeMoment L β 2).toReal) ^ 2) *
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  dsimp only [sq, squaredLoss, E]
  rw [hsplit, mul_assoc, ENNReal.mul_div_cancel hd ENNReal.ofReal_ne_top, ← mul_assoc,
    show (2 : ℝ≥0∞) * (1 / 2) = 1 by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul]
  unfold rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  have hdis := ssae_disjoint_cluster C.2.1 C.2.2
  have hA : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
  have hC : (C : Set Site).Nonempty := by
    obtain ⟨x, hx⟩ := C.2.1
    exact ⟨x, hx ▸ mem_cluster_self ω x⟩
  exact ssae_sq_point hL hβ _ _ hdis hA hC

end EntrySecondAttachmentSplit
end Z6
