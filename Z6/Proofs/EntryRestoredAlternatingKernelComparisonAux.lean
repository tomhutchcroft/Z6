module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.PhiBounds
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.MarkedAttachmentMeans
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.GForcingIdentity
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Kernel estimates for restoration of the alternating operator -/

public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary1339

private abbrev Site := Fin 6 → ℤ
private abbrev Freq := UnitAddTorus (Fin 6)

variable {L : ℕ} {β : ℝ≥0}

private theorem phase_summable {a : Site → ℝ} (ha : Summable a) (ha₀ : ∀ x, 0 ≤ a x)
    (θ : Freq) : Summable (fun z => (a z : ℂ) * mFourier z θ) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) ha)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha₀ z), Auxiliary257.norm_mFourier_eq_one, mul_one]

private theorem attach_transform (A : Finset Site) (θ : Freq) :
    (∑' x, (attachWeight L A x : ℂ) * mFourier x θ) =
      (∑' x, (interaction L x : ℂ) * mFourier x θ) * ∑ a ∈ A, mFourier a θ := by
  have hs (a : Site) := phase_summable (Auxiliary214.summable_J L a)
    (fun x => Bridge.interaction_nonneg L (x - a)) θ
  simp only [attachWeight, Complex.ofReal_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun a _ => hs a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.addRight a).tsum_eq (f := fun x : Site => (interaction L (x - a) : ℂ) *
    mFourier x θ), ← tsum_mul_right]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mFourier_add, mul_assoc]

private theorem attach_transform_neg (A : Finset Site) (θ : Freq) :
    (∑' x, (attachWeight L A x : ℂ) * mFourier (-x) θ) =
      (∑' x, (interaction L x : ℂ) * mFourier x θ) * conj (∑ a ∈ A, mFourier a θ) := by
  have hs (a : Site) : Summable (fun x : Site => (interaction L (x - a) : ℂ) *
      mFourier (-x) θ) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
      (Auxiliary214.summable_J L a))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L _),
      Auxiliary257.norm_mFourier_eq_one, mul_one]
  simp only [attachWeight, Complex.ofReal_sum, Finset.sum_mul, map_sum]
  rw [Summable.tsum_finsetSum (fun a _ => hs a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.addRight a).tsum_eq
    (f := fun x : Site => (interaction L (x - a) : ℂ) * mFourier (-x) θ),
    ← (Equiv.neg Site).tsum_eq (fun x => (interaction L x : ℂ) * mFourier x θ),
    ← tsum_mul_right]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Equiv.neg_apply, Bridge.interaction_neg,
    neg_add, mFourier_add, mFourier_neg, mul_assoc]

private theorem attach_translate (A : Finset Site) (z y : Site) :
    attachWeight L (A.image (· + z)) y = attachWeight L A (y - z) := by
  unfold attachWeight
  rw [Finset.sum_image (fun x _ x' _ h => add_right_cancel h)]
  exact Finset.sum_congr rfl fun a _ => by congr 1; abel

private theorem mark_finset (A : Finset Site) (θ : Freq) :
    fourierMark θ (A : Set Site) = (A.card : ℂ)⁻¹ * ∑ a ∈ A, mFourier a θ := by
  unfold fourierMark
  rw [← Finset.tsum_subtype]
  simp

private theorem full_transform (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A D : Finset Site) (θ : Freq) :
    let full (D' : Finset Site) := ∑' x : Site, ∑' y : Site,
      attachWeight L A x * (twoPoint L β (y - x)).toReal * attachWeight L D' y
    let Jhat := ∑' x, (interaction L x : ℂ) * mFourier x θ
    (∀ z : Site, 0 ≤ full (D.image (· + z))) ∧
    Summable (fun z : Site => full (D.image (· + z))) ∧
    Summable (fun z : Site => mFourier z θ * (full (D.image (· + z)) : ℂ)) ∧
    (∑' z : Site, mFourier z θ * (full (D.image (· + z)) : ℂ)) =
      Jhat ^ 2 * ((chiReal L β * phi L β θ : ℝ) : ℂ) *
        (∑ a ∈ A, mFourier a θ) * conj (∑ d ∈ D, mFourier d θ) := by
  intro full Jhat
  let a := attachWeight L A
  let d := attachWeight L D
  let τ : Site → ℝ := fun u => (twoPoint L β u).toReal
  let t (y : Site) := ∑' x, a x * τ (x - y)
  have ha := Auxiliary257.summable_attachWeight L A
  have hd := Auxiliary257.summable_attachWeight L D
  have ht₀ y : 0 ≤ t y := tsum_nonneg fun x =>
    mul_nonneg (attachWeight_nonneg L A x) ENNReal.toReal_nonneg
  have hconv := Auxiliary214.conv_transform (fun x => (a x : ℂ)) (fun u => (τ u : ℂ))
    (Auxiliary214.summable_norm_ofReal ha (attachWeight_nonneg L A))
    (Auxiliary214.summable_norm_ofReal (summable_twoPoint_toReal hβ) (fun _ => ENNReal.toReal_nonneg)) θ
  have hcast y : (t y : ℂ) = ∑' x, (a x : ℂ) * (τ (x - y) : ℂ) := by
    simp only [t, Complex.ofReal_tsum, Complex.ofReal_mul]
  simp_rw [← hcast] at hconv
  have ht : Summable t := by
    refine hconv.1.congr fun y => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (ht₀ y)]
  have heq z : full (D.image (· + z)) = ∑' y, t y * d (y - z) := by
    change (∑' x : Site, ∑' y : Site, a x * τ (y - x) *
      attachWeight L (D.image (· + z)) y) = _
    simp_rw [attach_translate, show ∀ y x : Site, τ (y - x) = τ (x - y) from fun y x => by
      dsimp only [τ]; rw [← neg_sub, twoPoint_neg]]
    have hp : Summable (fun p : Site × Site => a p.1 * τ (p.1 - p.2) * d (p.2 - z)) := by
      refine Summable.of_nonneg_of_le (g := fun p : Site × Site => a p.1 *
          τ (p.1 - p.2) * d (p.2 - z)) (f := fun p : Site × Site => a p.1 * d (p.2 - z))
        (fun p => mul_nonneg (mul_nonneg (attachWeight_nonneg L A p.1)
          ENNReal.toReal_nonneg) (attachWeight_nonneg L D (p.2 - z))) ?_ ?_
      · intro p
        have hτ : τ (p.1 - p.2) ≤ 1 := (ENNReal.toReal_le_toReal (twoPoint_ne_top L β _)
          ENNReal.one_ne_top).mpr (twoPoint_le_one L β _) |>.trans_eq ENNReal.toReal_one
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (attachWeight_nonneg L _ _) hτ) (attachWeight_nonneg L _ _)
      · exact ha.mul_of_nonneg ((Equiv.subRight z).summable_iff.2 hd)
          (attachWeight_nonneg L A) (fun _ => attachWeight_nonneg L D _)
    rw [← Summable.tsum_comm (f := fun x y : Site => a x * τ (x - y) * d (y - z)) hp]
    exact tsum_congr fun y => tsum_mul_right
  have hc := Auxiliary214.conv_transform (fun y => (t y : ℂ)) (fun y => (d y : ℂ))
    (Auxiliary214.summable_norm_ofReal ht ht₀)
    (Auxiliary214.summable_norm_ofReal hd (attachWeight_nonneg L D)) θ
  have hcast₂ z : (full (D.image (· + z)) : ℂ) =
      ∑' y, (t y : ℂ) * (d (y - z) : ℂ) := by
    rw [heq, Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
  have hn z : 0 ≤ full (D.image (· + z)) := by
    rw [heq]
    exact tsum_nonneg fun y => mul_nonneg (ht₀ y) (attachWeight_nonneg L D _)
  simp_rw [← hcast₂, Complex.norm_real, Real.norm_of_nonneg (hn _)] at hc
  refine ⟨hn, hc.1, (phase_summable hc.1 hn θ).congr (fun _ => mul_comm _ _), ?_⟩
  simp_rw [mul_comm (mFourier _ θ)]
  rw [hc.2, hconv.2, attach_transform, attach_transform_neg, Auxiliary214.tauhat_eq hβ]
  push_cast
  change (Jhat * _ * _ * _) = _
  ring

private noncomputable def restored (L : ℕ) (β : ℝ≥0) (A D : Finset Site) : ℝ :=
  ∑' x : Site, ∑' y : Site,
    attachWeight L A x * (twoPoint L β (y - x)).toReal * attachWeight L D y

private noncomputable def contactMass (L : ℕ) (β : ℝ≥0) (A D : Finset Site) : ℝ :=
  (∑' x : Site, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
    twoPointOff L β (A ∪ D) x y * ENNReal.ofReal (attachWeight L D y)).toReal

private noncomputable def transform (L : ℕ) (β : ℝ≥0)
    (κ : Finset Site → Finset Site → ℂ) (θ : Freq) (A D : Finset Site) : ℂ :=
  (∑' z, mFourier z θ * κ A (D.image (· + z))) /
    ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)

private noncomputable abbrev fullKernel (L : ℕ) (β : ℝ≥0) :=
  transform L β (fun A D => (restored L β A D : ℂ))

private noncomputable abbrev cutKernel (L : ℕ) (β : ℝ≥0) :=
  transform L β (markedContactKernel L β (fun _ _ _ _ => 1))

private noncomputable abbrev Jhat (L : ℕ) (θ : Freq) :=
  ∑' x : Site, (interaction L x : ℂ) * mFourier x θ

private noncomputable abbrev cap (L : ℕ) (β : ℝ≥0) := flowG L β ^ (-2 : ℤ)

private theorem contactMass_bounds (A D : Finset Site) :
    0 ≤ contactMass L β A D ∧ contactMass L β A D ≤ restored L β A D := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  let a (x : Site) := ENNReal.ofReal (attachWeight L A x)
  let d (y : Site) := ENNReal.ofReal (attachWeight L D y)
  let F (x y : Site) := a x * twoPoint L β (y - x) * d y
  have ha := Auxiliary257.tsum_ofReal_ne_top (attachWeight_nonneg L A) (Auxiliary257.summable_attachWeight L A)
  have hd := Auxiliary257.tsum_ofReal_ne_top (attachWeight_nonneg L D) (Auxiliary257.summable_attachWeight L D)
  have hf (x : Site) : (∑' y, F x y) ≤ a x * ∑' y, d y := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => mul_le_mul_left
      (mul_le_of_le_one_right' (twoPoint_le_one L β (y - x))) (d y)
  have hfin : (∑' x, ∑' y, F x y) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ha hd)
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum hf
  have hval : (∑' x, ∑' y, F x y).toReal = restored L β A D := by
    rw [ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) (hf x)]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_toReal_eq fun y => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L β _)) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L _ _)]
  rw [← hval]
  exact ENNReal.toReal_mono hfin (tsum_le_tsum fun x => tsum_le_tsum fun y =>
    mul_le_mul_left (mul_le_mul_right (Auxiliary227.twoPointOff_le_twoPoint L β (A ∪ D) x y) (a x)) (d y))

private theorem kernel_rank_one (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (θ : Freq) {A D : Finset Site}
    (hA : A.Nonempty) (hD : D.Nonempty) :
    fullKernel L β θ A D =
      Jhat L θ ^ 2 * ((phi L β θ / flowG L β ^ 2 : ℝ) : ℂ) *
        fourierMark θ A * conj (fourierMark θ D) := by
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hA' : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hD' : (D.card : ℂ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  have hG' : (flowG L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
  have hχ' : (chiReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ.ne'
  unfold fullKernel
  unfold transform
  simp only [restored]
  rw [(full_transform hβ A D θ).2.2.2,
    mark_finset, mark_finset, map_mul, map_inv₀, map_natCast]
  push_cast
  field_simp

private theorem phase_zero (z : Site) : mFourier z (0 : Freq) = 1 := by simp [mFourier]

private theorem full_at_zero (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) {A D : Finset Site}
    (hA : A.Nonempty) (hD : D.Nonempty) :
    fullKernel L β 0 A D = (cap L β : ℂ) := by
  have hJ : Jhat L 0 = 1 := by
    simp only [Jhat, phase_zero, mul_one, ← Complex.ofReal_tsum, Auxiliary269.tsum_interaction_eq_one hL,
      Complex.ofReal_one]
  have hp : phi L β 0 = 1 := by
    simp only [phi, phiHat, phase_zero, smul_eq_mul, mul_one, ← Complex.ofReal_tsum,
      tsum_normalizedTwoPoint hβ, Complex.ofReal_one, Complex.one_re]
  rw [kernel_rank_one hβ hG 0 hA hD, hJ, hp,
    Auxiliary75.mark_zero _ (Finset.finite_toSet A) (by simpa using hA),
    Auxiliary75.mark_zero _ (Finset.finite_toSet D) (by simpa using hD)]
  norm_num [zpow_neg, one_div]

private noncomputable def zeroContact (L : ℕ) (β : ℝ≥0) (A D : Finset Site) : ℝ :=
  (∑' z, contactMass L β A (D.image (· + z))) /
    (flowG L β ^ 2 * chiReal L β * A.card * D.card)

private theorem cut_at_zero (A D : Finset Site) :
    cutKernel L β 0 A D = (zeroContact L β A D : ℂ) := by
  unfold cutKernel transform zeroContact
  simp_rw [Auxiliary257.markedContactKernel_one, phase_zero, one_mul]
  rw [Complex.ofReal_div, Complex.ofReal_tsum]
  rfl

private theorem norm_difference (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (θ : Freq) {A D : Finset Site}
    (hA : A.Nonempty) (hD : D.Nonempty) :
    0 ≤ zeroContact L β A D ∧
    ‖fullKernel L β θ A D - cutKernel L β θ A D‖ ≤ cap L β - zeroContact L β A D := by
  let R (z : Site) := restored L β A (D.image (· + z))
  let Q (z : Site) := contactMass L β A (D.image (· + z))
  let N : ℝ := flowG L β ^ 2 * chiReal L β * A.card * D.card
  have hN : 0 < N := by
    dsimp only [N]
    have := Auxiliary214.chiReal_pos' hβ
    have := hA.card_pos
    have := hD.card_pos
    positivity
  have hQ z := contactMass_bounds (L := L) (β := β) A (D.image (· + z))
  have hR : Summable R := (full_transform hβ A D θ).2.1
  have hQs : Summable Q := Summable.of_nonneg_of_le (fun z => (hQ z).1)
    (fun z => (hQ z).2) hR
  have hcap : (∑' z, R z) / N = cap L β := by
    have h := full_at_zero hL hβ hG hA hD
    simp only [fullKernel, transform, phase_zero, one_mul, ← Complex.ofReal_tsum] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_div, R, N] using h)
  have hs (z : Site) : 0 ≤ R z - Q z := sub_nonneg.mpr (hQ z).2
  refine ⟨div_nonneg (tsum_nonneg fun z => (hQ z).1) hN.le, ?_⟩
  have he : fullKernel L β θ A D - cutKernel L β θ A D =
      (∑' z, (R z - Q z : ℝ) * mFourier z θ) / (N : ℂ) := by
    unfold fullKernel cutKernel transform
    simp only [Auxiliary257.markedContactKernel_one, mul_comm (mFourier _ θ)]
    change ((∑' z, (R z : ℂ) * mFourier z θ) / (N : ℂ) -
      (∑' z, (Q z : ℂ) * mFourier z θ) / (N : ℂ)) = _
    rw [← sub_div, ← (phase_summable hR (fun z => (hQ z).1.trans (hQ z).2) θ).tsum_sub
      (phase_summable hQs (fun z => (hQ z).1) θ)]
    simp only [Complex.ofReal_sub, sub_mul]
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le, ← hcap, zeroContact, ← sub_div,
    ← hR.tsum_sub hQs]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have hn (z : Site) : ‖(R z - Q z : ℝ) * mFourier z θ‖ = R z - Q z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs z), Auxiliary257.norm_mFourier_eq_one, mul_one]
  exact (norm_tsum_le_tsum_norm ((hR.sub hQs).congr fun z => (hn z).symm)).trans_eq (tsum_congr hn)

private noncomputable abbrev avg (L : ℕ) (β : ℝ≥0) (F : Finset Site → ℝ≥0∞) :=
  volumeBiased L β (finLift F)

private theorem avg_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Finset Site → ℝ≥0∞} (h : ∀ A, A.Nonempty → F A ≤ H A) :
    avg L β F ≤ avg L β H := by
  unfold avg
  rw [Auxiliary1208.volume_sum hβ, Auxiliary1208.volume_sum hβ]
  simp only [finLift_coe]
  exact tsum_le_tsum fun A => mul_le_mul_right (h A.1 A.2) _

private theorem avg_const (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℝ≥0∞) :
    avg L β (fun _ => c) = c := by
  unfold avg
  rw [Auxiliary1208.volume_sum hβ]
  simp only [finLift_coe, ENNReal.tsum_mul_right, Auxiliary1208.prob_total hβ, one_mul]

private theorem avg_add (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : Finset Site → ℝ≥0∞) :
    avg L β (fun A => F A + H A) = avg L β F + avg L β H := by
  unfold avg
  simp only [Auxiliary1208.volume_sum hβ, finLift_coe, mul_add, tsum_add]

private theorem avg_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → ℝ≥0∞) (c : ℝ≥0∞) :
    avg L β (fun A => c * F A) = c * avg L β F := by
  unfold avg
  simp only [Auxiliary1208.volume_sum hβ, finLift_coe, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun A => by ac_rfl

private theorem avg_ofReal (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → ℝ) (hF : ∀ A, A.Nonempty → 0 ≤ F A) :
    volumeBiasedComplex L β (fun _ A => finLift (fun D => (F D : ℂ)) A) =
      ((avg L β (fun A => ENNReal.ofReal (F A))).toReal : ℂ) := by
  let f : Set Site → ℝ := fun A => max 0 (finLift F A)
  have he (A : Set Site) (hA : A.Finite) (hn : A.Nonempty) :
      finLift (fun D => (F D : ℂ)) A = (f A : ℂ) := by
    obtain ⟨D, rfl⟩ := hA.exists_finset_coe
    have hn' : D.Nonempty := by simpa using hn
    simp only [f, finLift_coe, max_eq_right (hF D hn')]
  have hc : volumeBiasedComplex L β (fun _ A => finLift (fun D => (F D : ℂ)) A) =
      (volumeBiasedReal L β f : ℂ) := by
    unfold volumeBiasedComplex volumeBiasedReal
    rw [Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_)
    beta_reduce
    rw [Complex.ofReal_mul, he _ hw ⟨0, mem_cluster_self ω 0⟩]
  rw [hc, Auxiliary49.volumeBiasedReal_eq_toReal hβ f (fun _ => le_max_left _ _)]
  congr 2
  apply Auxiliary257.volumeBiased_congr hβ
  intro A hA hn
  obtain ⟨D, rfl⟩ := hA.exists_finset_coe
  have hn' : D.Nonempty := by simpa using hn
  simp only [f, finLift_coe, max_eq_right (hF D hn')]

private theorem contact_at_one (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) : contactOperator L β (fun _ => 1) A = (attachRate L β 1 A : ℂ) := by
  rw [← Auxiliary75.contact_zero hL hβ A, contactOperator, contactOperator, finLift_coe, finLift_coe]
  congr 2
  funext ω
  apply tsum_congr
  intro B
  by_cases hb : B.1.Finite
  · have hn : B.1.Nonempty := by
      obtain ⟨x, _, hx⟩ := B.2
      exact ⟨x, hx ▸ mem_cluster_self _ _⟩
    simp [Auxiliary75.mark_zero B.1 hb hn]
  · simp [Set.Infinite.encard_eq hb]

private theorem cov_one (z : Site) (A : Set Site) :
    (fun _ : Set Site => (1 : ℂ)) ((· + z) '' A) =
      mFourier z (0 : Freq) * (fun _ : Set Site => (1 : ℂ)) A := by simp [phase_zero]

private theorem contact_square_mass (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let T := contactOperator L β
    volumeBiasedComplex L β (fun _ A => T (T (fun _ => 1)) A) =
      ((1 + (eta1 L β).toReal : ℝ) : ℂ) := by
  intro T
  let e : Set Site → ℂ := fun _ => 1
  have h₂ : volumeBiased L β (fun A => ‖e A‖ₑ ^ 2) < ⊤ := by
    simp [e, Auxiliary265.volumeBiased_one hβ]
  have hcov : IsCovariant 0 e := by
    intro A _ z
    simp [e, phase_zero]
  have hTe := Auxiliary140.contact_covariant hL hβ e hcov h₂
  have hTe₂ := (Auxiliary140.contact_sq_le hL hβ e hcov h₂).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) h₂)
  have hsa := (contactOperator_self_adjoint hL hβ 0 e (T e) cov_one
    (fun z A => by
      by_cases hA : A.Finite
      · have hshift : z +ᵥ A = (· + z) '' A := by
          ext x
          simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z]
        simpa only [hshift] using hTe A hA z
      · have hi : ¬ ((· + z) '' A).Finite := fun hf => hA
            (hf.of_finite_image (fun _ _ _ _ h => add_right_cancel h))
        simp only [T, contactOperator, finLift, dite_eq_right hA, dite_eq_right hi, phase_zero, mul_zero])
    h₂ hTe₂).1
  rw [show (fun (_ : Bond → Bool) A => conj (e A) * T (T e) A) =
    (fun _ A => T (T e) A) by simp [e]] at hsa
  change volumeBiasedComplex L β (fun _ A => T (T e) A) = _
  rw [hsa]
  unfold volumeBiasedComplex
  have hs := Auxiliary819.weighted_square hL hβ (marked_attachment_means hL hβ).2.2
  have he : (∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (T e (cluster ω 0)) * T e (cluster ω 0)) ∂percolationMeasure L β) =
      ((∫ ω, Auxiliary818.aReal ω * (Auxiliary819.rateAt L β ω) ^ 2 ∂percolationMeasure L β : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_)
    obtain ⟨A, hA⟩ := hw.exists_finset_coe
    simp only [Auxiliary819.rateAt, Auxiliary818.aReal, ← hA, finLift_coe, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show T e (A : Set Site) = (attachRate L β 1 A : ℂ) from contact_at_one hL hβ A,
      Complex.conj_ofReal, pow_two]
  rw [he, hs, ← Complex.ofReal_div]
  congr 1
  field_simp [(Auxiliary214.chiReal_pos' hβ).ne']
  exact add_comm _ _

private noncomputable abbrev row (L : ℕ) (β : ℝ≥0) (F : Finset Site → ℂ) :=
  volumeBiasedComplex L β (fun _ A => finLift F A)

private theorem block_action (θ : Freq) (f : Set Site → ℂ) (hf : IsCovariant θ f)
    (A : Finset Site) :
    markedBlock L β (fun _ _ _ _ => 1) f A =
      row L β (fun D => cutKernel L β θ A D * f D) := by
  rw [markedBlock, finLift_coe]
  unfold row
  congr 1
  funext ω
  apply congrArg finLift
  funext D
  unfold cutKernel transform
  rw [div_mul_eq_mul_div, ← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro z
  rw [Finset.coe_vadd_finset, hf _ (Finset.finite_toSet D) z, Auxiliary257.finset_vadd_eq_image]
  ring

private theorem full_action (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (θ : Freq) (hp : 0 < phi L β θ) (f : Set Site → ℂ)
    {A : Finset Site} (hA : A.Nonempty) :
    row L β (fun D => fullKernel L β θ A D * f D) =
      (Jhat L θ ^ 2 * ((phi L β θ ^ 2 / flowG L β ^ 2 : ℝ) : ℂ)) *
        markProjection L β θ f A := by
  let c := Jhat L θ ^ 2 * ((phi L β θ / flowG L β ^ 2 : ℝ) : ℂ) * fourierMark θ A
  have he : row L β (fun D => fullKernel L β θ A D * f D) =
      c * clusterInner L β (fourierMark θ) f := by
    unfold row clusterInner
    rw [← Auxiliary265.volumeBiasedComplex_const_mul]
    unfold volumeBiasedComplex
    congr 1
    refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_)
    obtain ⟨D, hD⟩ := hw.exists_finset_coe
    have hD' : D.Nonempty := Finset.coe_nonempty.mp (hD ▸ ⟨0, mem_cluster_self ω 0⟩)
    simp only [← hD, finLift_coe, kernel_rank_one hβ hG θ hA hD', c, mul_assoc]
  rw [he, markProjection, Auxiliary265.normalizedMark_eq, Auxiliary265.inner_const_mul_left]
  have hsq := Real.sq_sqrt hp.le
  have hn : (Real.sqrt (phi L β θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  have hG' : (flowG L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
  have hsq' : (Real.sqrt (phi L β θ) : ℂ) ^ 2 = (phi L β θ : ℂ) := by exact_mod_cast hsq
  simp only [c, Complex.conj_ofReal]
  push_cast
  field_simp
  linear_combination
    (Jhat L θ ^ 2 * (phi L β θ : ℂ) * fourierMark θ A *
      clusterInner L β (fourierMark θ) f) * hsq'

private theorem row_moment_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) (K : Finset Site → ℂ) :
    ‖row L β (fun D => K D * f D)‖ₑ ^ 2 ≤
      avg L β (fun D => ‖K D‖ₑ ^ 2) * volumeBiased L β (fun D => ‖f D‖ₑ ^ 2) := by
  let F := finLift (fun D => K D * f D)
  let U := finLift (fun D => ‖K D‖ₑ)
  have h := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ F
  simp only [ofReal_norm] at h
  have h1 : volumeBiased L β (fun D => ENNReal.ofReal ‖F D‖) =
      volumeBiased L β (fun D => U D * ‖f D‖ₑ) := by
    apply Auxiliary257.volumeBiased_congr hβ
    intro D hD _
    obtain ⟨D, rfl⟩ := hD.exists_finset_coe
    simp only [F, U, finLift_coe, ofReal_norm, eNorm_mul]
  have h2 : volumeBiased L β (fun D => U D ^ 2) = avg L β (fun D => ‖K D‖ₑ ^ 2) := by
    apply Auxiliary257.volumeBiased_congr hβ
    intro D hD _
    obtain ⟨D, rfl⟩ := hD.exists_finset_coe
    simp only [U, finLift_coe]
  exact ((pow_le_pow_left' (h.trans_eq (by simpa only [ofReal_norm] using h1)) 2).trans
    (Auxiliary214.volumeBiased_cs hβ U (fun D => ‖f D‖ₑ))).trans_eq (by rw [h2])

private theorem row_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) (hf : volumeBiased L β (fun D => ‖f D‖ₑ ^ 2) < ⊤)
    (K H : Finset Site → ℂ) {M : ℝ} (hK : ∀ D, D.Nonempty → ‖K D‖ ≤ M)
    (hH : ∀ D, D.Nonempty → ‖H D‖ ≤ M) :
    row L β (fun D => K D * f D) - row L β (fun D => H D * f D) =
      row L β (fun D => (K D - H D) * f D) := by
  have hint (J : Finset Site → ℂ) (hJ : ∀ D, D.Nonempty → ‖J D‖ ≤ M) :
      Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        finLift (fun D => J D * f D) (cluster ω 0)) (percolationMeasure L β) := by
    let j := finLift (fun D => conj (J D))
    have hj : Auxiliary265.nsq L β j ≠ ⊤ := by
      change volumeBiased L β (fun D => ‖j D‖ₑ ^ 2) ≠ ⊤
      rw [Auxiliary1208.volume_sum hβ]
      refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) (a := ENNReal.ofReal M) ENNReal.ofReal_ne_top) ?_
      calc
        _ ≤ ∑' D : Auxiliary1208.Shape, Auxiliary1208.prob L β D * ENNReal.ofReal M ^ 2 := by
          refine tsum_le_tsum fun D => mul_le_mul_right (pow_le_pow_left' ?_ 2) _
          simp only [j, finLift_coe, ← ofReal_norm, Complex.norm_conj]
          exact ENNReal.ofReal_le_ofReal (hJ D.1 D.2)
        _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary1208.prob_total hβ, one_mul]
    refine (Auxiliary265.integrable_inner hβ hj hf.ne).congr ?_
    refine (Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_
    obtain ⟨D, hD⟩ := hw.exists_finset_coe
    simp [← hD, j, finLift_coe]
  unfold row volumeBiasedComplex
  rw [← sub_div, ← integral_sub (hint K hK) (hint H hH)]
  congr 1
  refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_)
  obtain ⟨D, hD⟩ := hw.exists_finset_coe
  simp only [← hD, finLift_coe, sub_mul, mul_sub]

private theorem cut_norm_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (θ : Freq) {A D : Finset Site}
    (hA : A.Nonempty) (hD : D.Nonempty) :
    ‖cutKernel L β θ A D‖ ≤ zeroContact L β A D := by
  let q (z : Site) := contactMass L β A (D.image (· + z))
  have hq z := contactMass_bounds (L := L) (β := β) A (D.image (· + z))
  have hs : Summable q := Summable.of_nonneg_of_le (fun z => (hq z).1)
    (fun z => (hq z).2) (full_transform hβ A D θ).2.1
  have hn (z : Site) : ‖mFourier z θ * (q z : ℂ)‖ = q z := by
    rw [norm_mul, Auxiliary257.norm_mFourier_eq_one, Complex.norm_real, Real.norm_of_nonneg (hq z).1, one_mul]
  have hχ := Auxiliary214.chiReal_pos' hβ
  have ha := hA.card_pos
  have hd := hD.card_pos
  unfold cutKernel transform zeroContact
  simp_rw [Auxiliary257.markedContactKernel_one]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    ((norm_tsum_le_tsum_norm (hs.congr fun z => (hn z).symm)).trans_eq (tsum_congr hn)) (by positivity)

private theorem full_norm_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (θ : Freq) {A D : Finset Site}
    (hA : A.Nonempty) (hD : D.Nonempty) :
    ‖fullKernel L β θ A D‖ ≤ cap L β := by
  obtain ⟨hp₀, hp, _, _⟩ := phi_bounds hL hβ θ
  have hj := Auxiliary214.norm_Jhat_le hL θ
  have ha := Auxiliary265.norm_fourierMark_le θ (A : Set Site)
  have hd := Auxiliary265.norm_fourierMark_le θ (D : Set Site)
  rw [kernel_rank_one hβ hG θ hA hD, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hp₀ (sq_nonneg _)), Complex.norm_conj]
  calc
    _ ≤ (1 : ℝ) ^ 2 * (1 / flowG L β ^ 2) * 1 * 1 := by
      gcongr
    _ = _ := by norm_num [cap, one_div, zpow_neg]

private theorem zeroContact_average (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    (hDiff : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (contactOperator L β (contactOperator L β (fun _ => 1)) (cluster ω 0) -
        markedBlock L β (fun _ _ _ _ => 1) (fun _ => 1) (cluster ω 0))) (percolationMeasure L β))
    (hMass : volumeBiasedComplex L β (fun _ A =>
      contactOperator L β (contactOperator L β (fun _ => 1)) A -
        markedBlock L β (fun _ _ _ _ => 1) (fun _ => 1) A) = ((boundaryMass L β).toReal : ℂ)) :
    let m := avg L β (fun A => avg L β (fun D => ENNReal.ofReal (zeroContact L β A D)))
    m < ⊤ ∧ m.toReal = 1 + (eta1 L β).toReal - (boundaryMass L β).toReal := by
  intro m
  let T := contactOperator L β
  let B := markedBlock L β (fun _ _ _ _ => 1)
  let e : Set Site → ℂ := fun _ => 1
  let q (A : Finset Site) := avg L β (fun D => ENNReal.ofReal (zeroContact L β A D))
  have hcap (A : Finset Site) (hA : A.Nonempty) : q A ≤ ENNReal.ofReal (cap L β) := by
    rw [← avg_const hβ (ENNReal.ofReal (cap L β))]
    exact avg_le hβ fun D hD => ENNReal.ofReal_le_ofReal
      (sub_nonneg.mp ((norm_nonneg _).trans (norm_difference hL hβ hG 0 hA hD).2))
  have hm : m < ⊤ := lt_of_le_of_lt
    ((avg_le hβ hcap).trans_eq (avg_const hβ _)) ENNReal.ofReal_lt_top
  have hq (A : Finset Site) (hA : A.Nonempty) : B e A = (q A).toReal := by
    dsimp only [B]
    rw [block_action 0 e (by intro A _ z; simp [e, phase_zero]), show
      (fun D : Finset Site => cutKernel L β 0 A D * e D) =
        (fun D => (zeroContact L β A D : ℂ)) by simp only [e, mul_one, cut_at_zero]]
    exact avg_ofReal hβ (zeroContact L β A) fun D hD =>
      (norm_difference hL hβ hG 0 hA hD).1
  have hB : volumeBiasedComplex L β (fun _ A => B e A) = (m.toReal : ℂ) := by
    refine Eq.trans ?_ (avg_ofReal hβ (fun A => (q A).toReal) (fun _ _ => ENNReal.toReal_nonneg))
      |>.trans ?_
    · unfold volumeBiasedComplex
      congr 1
      refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hw => ?_)
      obtain ⟨A, hA⟩ := hw.exists_finset_coe
      have ha : A.Nonempty := Finset.coe_nonempty.mp (hA ▸ ⟨0, mem_cluster_self ω 0⟩)
      simp only [← hA, finLift_coe, hq A ha]
    · congr 2
      exact le_antisymm (avg_le hβ fun A _ => ENNReal.ofReal_toReal_le)
        (avg_le hβ fun A hA => (ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcap A hA))).ge)
  have he₂ : Auxiliary265.nsq L β e < ⊤ := by simp [Auxiliary265.nsq, e, Auxiliary265.volumeBiased_one hβ]
  have hecov : IsCovariant 0 e := by intro A _ z; simp [e, phase_zero]
  have hT₂ (f : Set Site → ℂ) (hf : IsCovariant 0 f) (hf₂ : Auxiliary265.nsq L β f < ⊤) :
      Auxiliary265.nsq L β (T f) < ⊤ :=
    (Auxiliary140.contact_sq_le hL hβ f hf hf₂).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf₂)
  have hi := Auxiliary265.integrable_inner hβ he₂.ne
    (hT₂ (T e) (Auxiliary140.contact_covariant hL hβ e hecov he₂) (hT₂ e hecov he₂)).ne
  simp only [e, map_one, one_mul] at hi
  have hB' : volumeBiasedComplex L β (fun _ A => B e A) =
      volumeBiasedComplex L β (fun _ A => T (T e) A) -
        volumeBiasedComplex L β (fun _ A => T (T e) A - B e A) := by
    unfold volumeBiasedComplex
    rw [← sub_div, ← integral_sub hi hDiff]
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    dsimp only [T, B, e]
    ring
  rw [contact_square_mass hL hβ, hMass, hB, ← Complex.ofReal_sub] at hB'
  exact ⟨hm, Complex.ofReal_injective hB'⟩

private noncomputable abbrev defect (L : ℕ) (β : ℝ≥0) (A D : Finset Site) :=
  ENNReal.ofReal (cap L β - zeroContact L β A D)

private noncomputable abbrev gapValue (L : ℕ) (β : ℝ≥0) :=
  cap L β - 1 - (eta1 L β).toReal + (boundaryMass L β).toReal

private theorem defect_average (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    (hm : let m := avg L β (fun A => avg L β (fun D => ENNReal.ofReal (zeroContact L β A D)))
      m < ⊤ ∧ m.toReal = 1 + (eta1 L β).toReal - (boundaryMass L β).toReal) :
    0 ≤ gapValue L β ∧
      avg L β (fun A => avg L β (defect L β A)) = ENNReal.ofReal (gapValue L β) := by
  let m := avg L β (fun A => avg L β (fun D => ENNReal.ofReal (zeroContact L β A D)))
  let n := avg L β (fun A => avg L β (defect L β A))
  have he : n + m = ENNReal.ofReal (cap L β) := by
    unfold n m
    rw [← avg_add hβ]
    refine (le_antisymm (avg_le hβ fun A hA => ?_) (avg_le hβ fun A hA => ?_)).trans
      (avg_const hβ _)
    all_goals
      rw [← avg_add hβ, ← avg_const hβ (ENNReal.ofReal (cap L β))]
      refine avg_le hβ fun D hD => ?_
      have h := norm_difference hL hβ hG 0 hA hD
      rw [← ENNReal.ofReal_add ((norm_nonneg _).trans h.2) h.1, sub_add_cancel]
  have hn : n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_of_nonneg_right zero_le : n ≤ n + m).trans_eq he)
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hn hm.1.ne, ENNReal.toReal_ofReal (by positivity : 0 ≤ cap L β),
    hm.2] at h
  have hg : gapValue L β = n.toReal := by unfold gapValue; linarith
  exact ⟨hg ▸ ENNReal.toReal_nonneg, by rw [hg, ENNReal.ofReal_toReal hn]⟩

private theorem hs_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    (hm : avg L β (fun A => avg L β (defect L β A)) = ENNReal.ofReal (gapValue L β))
    (θ : Freq) :
    avg L β (fun A => avg L β (fun D => ‖fullKernel L β θ A D - cutKernel L β θ A D‖ₑ ^ 2)) ≤
      ENNReal.ofReal (cap L β * gapValue L β) := by
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ cap L β), ← hm, ← avg_mul hβ]
  refine avg_le hβ fun A hA => ?_
  rw [← avg_mul hβ]
  refine avg_le hβ fun D hD => ?_
  have h := norm_difference hL hβ hG θ hA hD
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₀ := (norm_nonneg _).trans h.2
  exact (pow_le_pow_left₀ (norm_nonneg _) h.2 2).trans
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (sub_le_self _ h.1) h₀)

end Auxiliary1339

end Z6
