module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound

/-! The second and fourth moments of normalized volume control the weights in the five Cauchy–Schwarz
estimates. -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev RootedShape := Set Site × Site

private theorem rooted_integrable {L : ℕ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → E)
    (hF : volumeBiased L β (fun A => ENNReal.ofReal ‖F A‖) < ⊤) :
    Integrable (fun q : RootedShape => F q.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ENNReal.ofReal ‖F A‖)]
  exact hF

private theorem biased_cs_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {w r g : Set Site → ℝ≥0∞} {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hw : volumeBiased L β (fun A => w A ^ 2) ≤ ENNReal.ofReal B)
    (hr : volumeBiased L β (fun A => r A ^ 2) ≤ ENNReal.ofReal d)
    (hg : ∀ A, g A ≤ w A * r A) :
    volumeBiased L β g ≤ ENNReal.ofReal (Real.sqrt B * Real.sqrt d) := by
  have hsq : volumeBiased L β g ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt B * Real.sqrt d)) ^ 2 := by
    calc
      volumeBiased L β g ^ 2 ≤ volumeBiased L β (fun A => w A * r A) ^ 2 :=
        pow_le_pow_left' (Auxiliary214.volumeBiased_mono _ _ hg) 2
      _ ≤ volumeBiased L β (fun A => w A ^ 2) * volumeBiased L β (fun A => r A ^ 2) :=
        Auxiliary214.volumeBiased_cs hβ w r
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal d := mul_le_mul' hw hr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg d)),
          mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hd]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
  simpa only [ENNReal.rpow_two] using hsq

private theorem attachment_error {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (W f : Set Site → ℝ) (hW : ∀ A, 0 ≤ W A) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hw : volumeBiased L β (fun A => ENNReal.ofReal (W A) ^ 2) ≤ ENNReal.ofReal B)
    (hf : volumeBiased L β (fun A => ENNReal.ofReal (f A ^ 2)) ≤ ENNReal.ofReal d) :
    let F (A : Set Site) := W A * f A * ‖fourierMark θ A‖ ^ 2
    Integrable (fun q : RootedShape => F q.1) (rootedLaw L β) ∧
      |volumeBiasedReal L β F| ≤ Real.sqrt B * Real.sqrt d := by
  let F (A : Set Site) := W A * f A * ‖fourierMark θ A‖ ^ 2
  have hf' : volumeBiased L β (fun A => ENNReal.ofReal |f A| ^ 2) ≤ ENNReal.ofReal d := by
    simpa only [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hf
  have hF : volumeBiased L β (fun A => ENNReal.ofReal ‖F A‖) ≤
      ENNReal.ofReal (Real.sqrt B * Real.sqrt d) := by
    refine biased_cs_bound hβ hB hd hw hf' fun A => ?_
    rw [← ENNReal.ofReal_mul (hW A)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW A),
      abs_of_nonneg (sq_nonneg ‖fourierMark θ A‖)]
    have hx := Auxiliary265.norm_fourierMark_le θ A
    calc
      W A * |f A| * ‖fourierMark θ A‖ ^ 2 ≤ W A * |f A| * 1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hW A) (abs_nonneg _))
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = _ := mul_one _
  refine ⟨rooted_integrable hβ F (hF.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have h := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ (fun A => (F A : ℂ))
  rw [volumeBiasedComplex_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg d))).mp
  exact h.trans (by simpa only [Complex.norm_real] using hF)

private theorem residual_error {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (W : Set Site → ℝ) (hW : ∀ A, 0 ≤ W A) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hw : volumeBiased L β (fun A => ENNReal.ofReal (W A) ^ 2) ≤ ENNReal.ofReal B)
    (hr : markVariance L β θ ≤ ENNReal.ofReal d) :
    let G (A : Set Site) := (W A : ℂ) * fourierMark θ A
    Integrable (fun q : RootedShape => conj (G q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
      |(clusterInner L β G (markResidual L β θ)).re| ≤ Real.sqrt B * Real.sqrt d := by
  let G (A : Set Site) := (W A : ℂ) * fourierMark θ A
  let F (A : Set Site) := conj (G A) * markResidual L β θ A
  have hr' : volumeBiased L β (fun A => ENNReal.ofReal ‖markResidual L β θ A‖ ^ 2) ≤
      ENNReal.ofReal d := by
    simpa only [markVariance, ofReal_norm, eNorm_eq_nnNorm] using hr
  have hF : volumeBiased L β (fun A => ENNReal.ofReal ‖F A‖) ≤
      ENNReal.ofReal (Real.sqrt B * Real.sqrt d) := by
    refine biased_cs_bound hβ hB hd hw hr' fun A => ?_
    rw [← ENNReal.ofReal_mul (hW A)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [F, G]
    rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW A)]
    calc
      W A * ‖fourierMark θ A‖ * ‖markResidual L β θ A‖ ≤
          W A * 1 * ‖markResidual L β θ A‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Auxiliary265.norm_fourierMark_le θ A) (hW A)) (norm_nonneg _)
      _ = _ := by rw [mul_one]
  refine ⟨rooted_integrable hβ F (hF.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  apply (Complex.abs_re_le_norm _).trans
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg d))).mp
  exact (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ F).trans hF

private theorem centred_attach_variance {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (a : ℝ)
    (ha : volumeBiasedReal L β (finLift (attachRate L β j)) = a) :
    volumeBiased L β (fun A => ENNReal.ofReal ((finLift (attachRate L β j) A - a) ^ 2)) =
      volumeBiased L β (finLift fun A => ENNReal.ofReal
        ((attachRate L β j A - volumeBiasedReal L β (finLift (attachRate L β j))) ^ 2)) := by
  refine Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_
  obtain ⟨S, rfl⟩ := hA.exists_finset_coe
  rw [ha, finLift_coe, finLift_coe]

set_option linter.unusedVariables false in
theorem volume_marked_evolution_error_bound_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_marked_attachment_means : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
      volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    |e₁| + |e₂| ≤ C * Real.sqrt (flowLambda L β) := by
  obtain ⟨B, hB, L₀, hmom⟩ := h_stopped_normalized_volume_moments 5 δ M c₀ K K' hc₀ hc₀₁
  refine ⟨8 * Real.sqrt B, mul_pos (by norm_num) (Real.sqrt_pos.2 hB), max 1 L₀, ?_⟩
  intro L hL T hT β hβ hs ht θ X Z D ZX inner f₁ e₁ f₂ f₃ e₂
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : L₀ ≤ L := (le_max_right _ _).trans hL
  have hm := hmom L hL₀ T hT β hβ hs ht
  have hZ : ∀ A, 0 ≤ Z A := fun A =>
    div_nonneg ENNReal.toReal_nonneg (Auxiliary214.zetaReal_pos' hβ).le
  have hw₁ : volumeBiased L β (fun A => ENNReal.ofReal (Z A) ^ 2) ≤ ENNReal.ofReal B := by
    obtain ⟨_, hle, heq⟩ := hm 3 (by decide) (by decide)
    exact heq.le.trans (ENNReal.ofReal_le_ofReal hle)
  have hw₂ : volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ 2) ^ 2) ≤ ENNReal.ofReal B := by
    obtain ⟨_, hle, heq⟩ := hm 5 (by decide) (by decide)
    simp_rw [ENNReal.ofReal_pow (hZ _), ← pow_mul]
    exact heq.le.trans (ENNReal.ofReal_le_ofReal hle)
  let d := flowLambda L β
  have hd : 0 ≤ d := by
    unfold d flowLambda continuumC4
    have hS := flowS_nonneg L β
    have hπ := Real.pi_pos
    positivity
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    rw [entryS0_eq] at hs ⊢
    linarith [sq_nonneg (1 + Real.log (rangeCount L))]
  have hp := hT.1.2.2.2 (β : ℝ) β.coe_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal]) hs' ht
  have hvar : eta1 L β + eta2 L β + ⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ ≤
      ENNReal.ofReal d := by
    simpa only [Real.toNNReal_coe] using hp.2.2.2.1
  have hη₁ : eta1 L β ≤ ENNReal.ofReal d :=
    (le_add_right (le_add_right le_rfl)).trans hvar
  have hη₂ : eta2 L β ≤ ENNReal.ofReal d :=
    (le_add_right (le_add_left le_rfl)).trans hvar
  have hres : markVariance L β θ ≤ ENNReal.ofReal d :=
    (le_iSup (markVariance L β) θ).trans ((le_add_left le_rfl).trans hvar)
  obtain ⟨_, hD₂, hD₁⟩ := h_marked_attachment_means L hL₁ β hβ
  have hcent₁ : volumeBiased L β (fun A => ENNReal.ofReal ((D 1 A - 1) ^ 2)) ≤
      ENNReal.ofReal d :=
    (centred_attach_variance hβ 1 1 hD₁).le.trans hη₁
  have hcent₂ : volumeBiased L β (fun A => ENNReal.ofReal ((D 2 A - 1 - vRate L β / 3) ^ 2)) ≤
      ENNReal.ofReal d := by
    simp_rw [sub_sub]
    exact (centred_attach_variance hβ 2 (1 + vRate L β / 3) hD₂).le.trans hη₂
  obtain ⟨hf₁, hb₁⟩ :=
    attachment_error hβ θ Z (fun A => D 1 A - 1) hZ hB.le hd hw₁ hcent₁
  obtain ⟨hf₂, hb₂⟩ :=
    attachment_error hβ θ (fun A => Z A ^ 2) (fun A => D 1 A - 1)
      (fun _ => sq_nonneg _) hB.le hd hw₂ hcent₁
  obtain ⟨hf₃, hb₃⟩ :=
    attachment_error hβ θ Z (fun A => D 2 A - 1 - vRate L β / 3) hZ hB.le hd hw₁ hcent₂
  have hR₁ : Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
      |(inner (ZX 1) (markResidual L β θ)).re| ≤ Real.sqrt B * Real.sqrt d := by
    simpa only [inner, ZX, pow_one] using residual_error hβ θ Z hZ hB.le hd hw₁ hres
  have hR₂ : Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
      |(inner (ZX 2) (markResidual L β θ)).re| ≤ Real.sqrt B * Real.sqrt d := by
    simpa only [inner, ZX, Complex.ofReal_pow] using
      residual_error hβ θ (fun A => Z A ^ 2) (fun _ => sq_nonneg _) hB.le hd hw₂ hres
  refine ⟨hf₁, hR₁.1, hf₂, hf₃, hR₂.1, ?_⟩
  have he₁ := abs_add_le (volumeBiasedReal L β f₁) (2 * (inner (ZX 1) (markResidual L β θ)).re)
  have he₂ := abs_add_le
    (2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃)
    (2 * (inner (ZX 2) (markResidual L β θ)).re)
  have he₂' := abs_add_le (2 * volumeBiasedReal L β f₂) (volumeBiasedReal L β f₃)
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at he₁ he₂ he₂'
  change |e₁| ≤ _ at he₁
  change |e₂| ≤ _ at he₂
  change |volumeBiasedReal L β f₁| ≤ _ at hb₁
  change |volumeBiasedReal L β f₂| ≤ _ at hb₂
  change |volumeBiasedReal L β f₃| ≤ _ at hb₃
  change |e₁| + |e₂| ≤ 8 * Real.sqrt B * Real.sqrt d
  linarith only [he₁, he₂, he₂', hb₁, hb₂, hb₃, hR₁.2, hR₂.2]

end Z6

end
