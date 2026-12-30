module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux3
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux4
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux5
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux6
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux7
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux8
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: the four truncation errors and the first variance
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

theorem sa_symm {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : PairInputs L β) {θ : UnitAddTorus (Fin 6)} (f g : Set Site → ℂ) (hf : IsCovariant θ f)
    (hg : IsCovariant θ g) (hf2 : volumeBiased L β (fun K => ‖f K‖ₑ ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) < ⊤) :
    clusterInner L β f (contactOperator L β g) =
      clusterInner L β (contactOperator L β f) g :=
  (sa_pair hL hβ P.mean P.first P.second P.sa f g hf hg hf2 hg2).1

theorem inner_left_sub {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u1 u2 w : Set Site → ℂ) (h1 : volumeBiased L β (fun K => ‖u1 K‖ₑ ^ 2) < ⊤)
    (h2 : volumeBiased L β (fun K => ‖u2 K‖ₑ ^ 2) < ⊤)
    (hw : volumeBiased L β (fun K => ‖w K‖ₑ ^ 2) < ⊤) :
    clusterInner L β u1 w - clusterInner L β u2 w =
      clusterInner L β (fun K => u1 K - u2 K) w := by
  have := vbc_sub hβ (fun K => conj (u1 K) * w K) (fun K => conj (u2 K) * w K)
    (by simpa only [eNorm_mul] using vb_prod_lt_top hβ h1 hw)
    (by simpa only [eNorm_mul] using vb_prod_lt_top hβ h2 hw)
  unfold clusterInner
  rw [← this]
  congr 1
  funext _ K
  simp only [map_sub, sub_mul]

theorem inner_right_sub {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u w1 w2 : Set Site → ℂ) (hu : volumeBiased L β (fun K => ‖u K‖ₑ ^ 2) < ⊤)
    (h1 : volumeBiased L β (fun K => ‖w1 K‖ₑ ^ 2) < ⊤)
    (h2 : volumeBiased L β (fun K => ‖w2 K‖ₑ ^ 2) < ⊤) :
    clusterInner L β u w1 - clusterInner L β u w2 =
      clusterInner L β u (fun K => w1 K - w2 K) := by
  have := vbc_sub hβ (fun K => conj (u K) * w1 K) (fun K => conj (u K) * w2 K)
    (by simpa only [eNorm_mul] using vb_prod_lt_top hβ hu h1)
    (by simpa only [eNorm_mul] using vb_prod_lt_top hβ hu h2)
  unfold clusterInner
  rw [← this]
  congr 1
  funext _ K
  simp only [mul_sub]

theorem sub_cutPart (L : ℕ) (β : ℝ≥0) (H : ℝ) (f : Set Site → ℂ) :
    (fun K => f K - cutPart L β H f K) = tailPart L β H f := by
  funext K
  have := cutPart_add_tailPart L β H f K
  linear_combination this

theorem norm_le_of_enorm_le {z : ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ‖z‖ₑ ≤ ENNReal.ofReal b) :
    ‖z‖ ≤ b := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp h

theorem pair_real {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : PairInputs L β) {m : ℕ} {C : ℝ} (hC : MomBound L β (4 * m + 1) C)
    (heta : eta1 L β ≤ 1) {θ : UnitAddTorus (Fin 6)} (u v : Set Site → ℂ)
    (hu : IsCovariant θ u) (hv : IsCovariant θ v) (hue : Env L β m u) (hve : Env L β m v)
    {R Q : ℝ} (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hUu : volumeBiased L β (fun K => ‖u K‖ₑ ^ 4) ≤ ENNReal.ofReal R)
    (hUv : volumeBiased L β (fun K => ‖v K‖ₑ ^ 4) ≤ ENNReal.ofReal Q) :
    ‖clusterInner L β u (contactOperator L β v)‖ ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := pair_bound' hL hβ P hC u v hu hv hue hve
  have h2' : (1 + eta1 L β) ≤ 2 := by
    calc 1 + eta1 L β ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  have a1 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have a2 : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR _
  have a3 : 0 ≤ Q ^ (1 / 4 : ℝ) := Real.rpow_nonneg hQ _
  refine norm_le_of_enorm_le (mul_nonneg (mul_nonneg a1 a2) a3) ?_
  refine (h1.trans h2).trans ?_
  have e : ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) =
      (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal R ^ (1 / 4 : ℝ) *
        ENNReal.ofReal Q ^ (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_mul (mul_nonneg a1 a2), ENNReal.ofReal_mul a1,
      ← ENNReal.ofReal_rpow_of_nonneg hR (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hQ (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
    simp
  rw [e]
  gcongr

theorem inner_mark_left_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (u : Set Site → ℂ) :
    ‖clusterInner L β u (fourierMark θ)‖ₑ ≤ volumeBiased L β (fun K => ‖u K‖ₑ) := by
  refine (enorm_inner_le hβ _ _).trans (vb_mono_fin hβ fun A => ?_)
  calc ‖u A‖ₑ * ‖fourierMark θ A‖ₑ ≤ ‖u A‖ₑ * 1 := by gcongr; exact enorm_mark_le A
    _ = _ := mul_one _

theorem inner_mark_right_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (u : Set Site → ℂ) :
    ‖clusterInner L β (fourierMark θ) u‖ₑ ≤ volumeBiased L β (fun K => ‖u K‖ₑ) := by
  refine (enorm_inner_le hβ _ _).trans (vb_mono_fin hβ fun A => ?_)
  calc ‖fourierMark θ A‖ₑ * ‖u A‖ₑ ≤ 1 * ‖u A‖ₑ := by gcongr; exact enorm_mark_le A
    _ = _ := one_mul _

theorem vb_mark_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    volumeBiased L β (fun K => ‖fourierMark θ K‖ₑ ^ 2) < ⊤ := by
  refine lt_of_le_of_lt (vb_mono_fin hβ (G := fun _ => 1) fun A => ?_)
    (by rw [Auxiliary265.volumeBiased_one hβ]; exact ENNReal.one_lt_top)
  calc ‖fourierMark θ A‖ₑ ^ 2 ≤ 1 ^ 2 := by gcongr; exact enorm_mark_le A
    _ = 1 := one_pow 2

theorem one_div_le_rpow {H : ℝ} (hH : 1 ≤ H) : 1 / H ≤ (1 / H) ^ (1 / 4 : ℝ) := by
  have hp : 0 < 1 / H := by positivity
  have h1 : 1 / H ≤ 1 := by rw [div_le_one (by linarith)]; exact hH
  calc 1 / H = (1 / H) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num)

theorem tail_estimate {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : PairInputs L β) {m : ℕ} {C : ℝ} (hC : MomBound L β (4 * m + 1) C) (hC0 : 0 ≤ C)
    {H : ℝ} (hH : 1 ≤ H) (heta : eta1 L β ≤ 1) {θ : UnitAddTorus (Fin 6)}
    (f g : Set Site → ℂ) (hf : IsCovariant θ f) (hg : IsCovariant θ g)
    (hfe : Env L β m f) (hge : Env L β m g) :
    ‖clusterInner L β f (contactOperator L β g) -
        clusterInner L β (cutPart L β H f) (contactOperator L β g)‖ +
      ‖clusterInner L β (cutPart L β H f) (contactOperator L β g) -
        clusterInner L β (cutPart L β H f) (contactOperator L β (cutPart L β H g))‖ +
      ‖clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g -
        clusterInner L β (cutPart L β H f) (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ +
      ‖clusterInner L β (cutPart L β H f) (fourierMark θ) * clusterInner L β (fourierMark θ) g -
        clusterInner L β (cutPart L β H f) (fourierMark θ) *
          clusterInner L β (fourierMark θ) (cutPart L β H g)‖ ≤
    (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (32 * C) ^ (1 / 4 : ℝ) * (16 * (1 + C)) ^ (1 / 4 : ℝ) +
      16 * C * (1 + C)) * (1 / H) ^ (1 / 4 : ℝ) := by
  have hHp : 0 < H := by linarith
  have hfc := env_cutPart (L := L) (β := β) (m := m) H hfe
  have hgc := env_cutPart (L := L) (β := β) (m := m) H hge
  have hft := env_tailPart (L := L) (β := β) (m := m) H hfe
  have hgt := env_tailPart (L := L) (β := β) (m := m) H hge
  have cfc := isCovariant_cutPart L β θ H hf
  have cgc := isCovariant_cutPart L β θ H hg
  have E2 : ∀ {h : Set Site → ℂ}, Env L β m h →
      volumeBiased L β (fun K => ‖h K‖ₑ ^ 2) < ⊤ := fun he =>
    lt_of_le_of_lt (vb_env_pow hβ hC he (by norm_num)) ENNReal.ofReal_lt_top
  have E1 : ∀ {h : Set Site → ℂ}, Env L β m h →
      volumeBiased L β (fun K => ‖h K‖ₑ) ≤ ENNReal.ofReal (2 * (1 + C)) := by
    intro h he
    simpa using vb_env_pow hβ hC he (j := 1) (by norm_num)
  have T1 : ∀ {h : Set Site → ℂ}, Env L β m h →
      volumeBiased L β (fun K => ‖tailPart L β H h K‖ₑ) ≤ ENNReal.ofReal (4 / H * C) := by
    intro h he
    have := vb_tail_pow hβ hC hH he (j := 1) le_rfl (by norm_num)
    convert this using 3
    · simp
    · norm_num
  have U4 : ∀ {h : Set Site → ℂ}, Env L β m h →
      volumeBiased L β (fun K => ‖h K‖ₑ ^ 4) ≤ ENNReal.ofReal (16 * (1 + C)) := by
    intro h he
    have := vb_env_pow hβ hC he (j := 4) le_rfl
    convert this using 3
    norm_num
  have UT4 : ∀ {h : Set Site → ℂ}, Env L β m h →
      volumeBiased L β (fun K => ‖tailPart L β H h K‖ₑ ^ 4) ≤ ENNReal.ofReal (32 * C / H) := by
    intro h he
    have := vb_tail_pow hβ hC hH he (j := 4) (by norm_num) le_rfl
    convert this using 3
    ring_nf
  have hX := vb_mark_sq (L := L) (β := β) hβ θ
  -- A1
  have A1 : clusterInner L β f (contactOperator L β g) -
      clusterInner L β (cutPart L β H f) (contactOperator L β g) =
      clusterInner L β (tailPart L β H f) (contactOperator L β g) := by
    have := inner_left_sub hβ f (cutPart L β H f) (contactOperator L β g) (E2 hfe) (E2 hfc)
      (vb_energy_T hL hβ g hg (E2 hge))
    rw [this, sub_cutPart]
  -- A2
  have A2 : clusterInner L β (cutPart L β H f) (contactOperator L β g) -
      clusterInner L β (cutPart L β H f) (contactOperator L β (cutPart L β H g)) =
      clusterInner L β (cutPart L β H f) (contactOperator L β (tailPart L β H g)) := by
    rw [sa_symm hL hβ P _ g cfc hg (E2 hfc) (E2 hge),
      sa_symm hL hβ P _ (cutPart L β H g) cfc cgc (E2 hfc) (E2 hgc),
      sa_symm hL hβ P _ (tailPart L β H g) cfc (isCovariant_tailPart L β θ H hg) (E2 hfc) (E2 hgt)]
    have := inner_right_sub hβ (contactOperator L β (cutPart L β H f)) g (cutPart L β H g)
      (vb_energy_T hL hβ _ cfc (E2 hfc)) (E2 hge) (E2 hgc)
    rw [this, sub_cutPart]
  -- A3
  have A3 : clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g -
      clusterInner L β (cutPart L β H f) (fourierMark θ) * clusterInner L β (fourierMark θ) g =
      clusterInner L β (tailPart L β H f) (fourierMark θ) * clusterInner L β (fourierMark θ) g := by
    rw [← sub_mul, inner_left_sub hβ f (cutPart L β H f) _ (E2 hfe) (E2 hfc) hX, sub_cutPart]
  -- A4
  have A4 : clusterInner L β (cutPart L β H f) (fourierMark θ) * clusterInner L β (fourierMark θ) g -
      clusterInner L β (cutPart L β H f) (fourierMark θ) *
        clusterInner L β (fourierMark θ) (cutPart L β H g) =
      clusterInner L β (cutPart L β H f) (fourierMark θ) *
        clusterInner L β (fourierMark θ) (tailPart L β H g) := by
    rw [← mul_sub, inner_right_sub hβ _ g (cutPart L β H g) hX (E2 hge) (E2 hgc), sub_cutPart]
  rw [A1, A2, A3, A4]
  have s0 : 0 ≤ (1 / H) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hsl := one_div_le_rpow hH
  -- bounds
  have b1 := pair_real hL hβ P hC heta (tailPart L β H f) g (isCovariant_tailPart L β θ H hf) hg
    hft hge (R := 32 * C / H) (Q := 16 * (1 + C)) (by positivity) (by positivity) (UT4 hfe)
    (U4 hge)
  have b2 := pair_real hL hβ P hC heta (cutPart L β H f) (tailPart L β H g) cfc
    (isCovariant_tailPart L β θ H hg) hfc hgt (R := 16 * (1 + C)) (Q := 32 * C / H)
    (by positivity) (by positivity) (U4 hfc) (UT4 hge)
  have hpow : (32 * C / H) ^ (1 / 4 : ℝ) = (32 * C) ^ (1 / 4 : ℝ) * (1 / H) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  rw [hpow] at b1 b2
  have c3 : ‖clusterInner L β (tailPart L β H f) (fourierMark θ)‖ ≤ 4 / H * C :=
    norm_le_of_enorm_le (by positivity) ((inner_mark_left_le hβ θ _).trans (T1 hfe))
  have c4 : ‖clusterInner L β (fourierMark θ) g‖ ≤ 2 * (1 + C) :=
    norm_le_of_enorm_le (by positivity) ((inner_mark_right_le hβ θ _).trans (E1 hge))
  have c5 : ‖clusterInner L β (cutPart L β H f) (fourierMark θ)‖ ≤ 2 * (1 + C) :=
    norm_le_of_enorm_le (by positivity) ((inner_mark_left_le hβ θ _).trans (E1 hfc))
  have c6 : ‖clusterInner L β (fourierMark θ) (tailPart L β H g)‖ ≤ 4 / H * C :=
    norm_le_of_enorm_le (by positivity) ((inner_mark_right_le hβ θ _).trans (T1 hge))
  have d3 : ‖clusterInner L β (tailPart L β H f) (fourierMark θ) *
      clusterInner L β (fourierMark θ) g‖ ≤ 4 / H * C * (2 * (1 + C)) := by
    rw [norm_mul]
    exact mul_le_mul c3 c4 (norm_nonneg _) (by positivity)
  have d4 : ‖clusterInner L β (cutPart L β H f) (fourierMark θ) *
      clusterInner L β (fourierMark θ) (tailPart L β H g)‖ ≤ 2 * (1 + C) * (4 / H * C) := by
    rw [norm_mul]
    exact mul_le_mul c5 c6 (norm_nonneg _) (by positivity)
  have e3 : 4 / H * C * (2 * (1 + C)) ≤ 8 * C * (1 + C) * (1 / H) ^ (1 / 4 : ℝ) := by
    have : 4 / H * C * (2 * (1 + C)) = 8 * C * (1 + C) * (1 / H) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsl (by positivity)
  have e4 : 2 * (1 + C) * (4 / H * C) ≤ 8 * C * (1 + C) * (1 / H) ^ (1 / 4 : ℝ) := by
    have : 2 * (1 + C) * (4 / H * C) = 8 * C * (1 + C) * (1 / H) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsl (by positivity)
  have g1 : (2 : ℝ) ^ (1 / 2 : ℝ) * ((32 * C) ^ (1 / 4 : ℝ) * (1 / H) ^ (1 / 4 : ℝ)) *
      (16 * (1 + C)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (32 * C) ^ (1 / 4 : ℝ) *
      (16 * (1 + C)) ^ (1 / 4 : ℝ) * (1 / H) ^ (1 / 4 : ℝ) := by ring
  have g2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (16 * (1 + C)) ^ (1 / 4 : ℝ) *
      ((32 * C) ^ (1 / 4 : ℝ) * (1 / H) ^ (1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) *
      (32 * C) ^ (1 / 4 : ℝ) * (16 * (1 + C)) ^ (1 / 4 : ℝ) * (1 / H) ^ (1 / 4 : ℝ) := by ring
  rw [g1] at b1
  rw [g2] at b2
  nlinarith [b1, b2, d3, d4, e3, e4]

theorem eta_small
    (h_occ : ∀    (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
            (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
          let M := 4 * Bbar
          ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
          ∃ K K' : ℕ → ℝ,
          ∀ (ε ς τ W P wide : ℝ),
            0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
          ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
          ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
          ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
          ∀ Klook : ℝ, 0 ≤ Klook →
          ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
            0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
          ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
            radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
          ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
          ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
          ∃ Cfixed > (0 : ℝ),
          ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
            (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
            (∀ T ≥ entryS0 L,
              EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
                rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
                CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
              ClockStoppedBounds L δ M (entryS0 L) T ∧
              ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
                flowTime L β ∈ Set.Icc (entryS0 L) T →
                flowB L β ≤ M / 2 ∧
                ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                  volumeMoment L β k < ⊤ ∧
                  (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
            (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
              eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
            ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
              ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
                |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
                ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
                  F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ t₁ : ℝ, ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L → t₁ ≤ flowTime L β → eta1 L β ≤ 1 := by
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, -, -, -, -, K, K', hK⟩ :=
    h_occ 1e-8 2 (by norm_num) le_rfl (by norm_num) 1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨rankMax, -, -, -, γ, ce, -, -, hK2⟩ :=
    hK 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r1, a1, r2, a2, -, -, -, -, hR⟩ := hK2 0 0 0 0 1 le_rfl 0 le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, -, Cmom, -, L₀, hL₀1, hL₀⟩ := hR r1 a1 r2 a2 le_rfl le_rfl le_rfl le_rfl
  refine ⟨L₀, hL₀1, fun L hL => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := hL₀ L hL
  obtain ⟨t₁, ht₁0, ht₁⟩ := h4 0 le_rfl 1 one_pos
  refine ⟨t₁, fun β hβ ht => ?_⟩
  have h5 := (ht₁ β hβ ht).1
  have h6 := h3 β hβ (ht₁0.trans ht)
  have h7 : flowLambda L β ≤ 1 := by
    have := h5
    have h8 := le_abs_self (flowLambda L β)
    have h9 := abs_nonneg (uRate L β)
    have h10 := abs_nonneg (vRate L β)
    linarith
  calc eta1 L β ≤ eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) := by
        rw [add_assoc]; exact le_self_add
    _ ≤ ENNReal.ofReal (flowLambda L β) := h6
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h7
    _ = 1 := ENNReal.ofReal_one

end Auxiliary2671
end Z6
