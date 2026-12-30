module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.ScalarFourierProfileComparison
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.PhiBounds
import Z6.Proofs.FourierVarianceThresholds

/-!
# Coarse operator stops

We use the weighted shape representation of the alternating operator to pass from left projection
and the Rayleigh estimate to a norm bound.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1191

open Auxiliary386
open Auxiliary77 (Shape)
open scoped lp

open ContinuousLinearMap

private theorem adjoint_block {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    adjoint (blockOp hL p) = blockOp hL p := by
  ext x A
  let e : H Shape := lp.single 2 A 1
  have hcol : blockOp hL p e = rowVec hL p A := by
    ext C
    rw [block_apply, tsum_eq_single A]
    · change _ * lp.single (E := fun _ : Shape => ℂ) 2 A 1 A = coord p A C
      rw [lp.single_apply_self, mul_one, coord, map_mul, map_mul, Auxiliary77.kernel_hermitian]
      simp only [sqrtWeight, Complex.conj_ofReal]
      ring
    · intro D hD
      rw [show e D = 0 from lp.single_apply_ne _ _ _ hD, mul_zero]
  have he := adjoint_inner_right (blockOp hL p) e x
  rw [hcol, show e = lp.single (E := fun _ : Shape => ℂ) 2 A 1 from rfl,
    lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at he
  rw [he, blockOp, operatorFromRows_apply]
  rfl

private theorem norm_left {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    F22.clusterOperatorNorm L p.1 p.2 (fun f => perp p (block L p.1 f)) =
      ‖(perpOp hL p).comp (blockOp hL p)‖ₑ := by
  apply norm_bridge
  · intro x A hA
    change blockOp hL p x A - projOp hL p (blockOp hL p x) A = 0
    rw [block_support hL p _ A hA, proj_support hL p _ A hA, sub_zero]
  · intro f x hf hx
    have hM := block_moves hL p hf (sq_of_agrees hx)
    exact ⟨perp_moves hM, perp_agrees hL p hM (block_agrees hL p hf hx)⟩

private theorem inner_block {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    inner ℂ (uVec hL p) (blockOp hL p (uVec hL p)) =
      clusterInner L p.1 (unitMark p) (block L p.1 (unitMark p)) := by
  have hc : IsCovariant p.2 (unitMark p) := covariant_of_moves (mark_moves p)
    (by simp [unitMark, normalizedMark, fourierMark])
  have hx := block_agrees hL p hc (weightedVec_agrees p (unitMark p) (mark_sq hL p).summable)
  have hm := block_moves hL p hc (mark_sq hL p).summable
  rw [lp.inner_eq_tsum, ← Auxiliary120.anchored_pairing p.1.property.2 Auxiliary120.anchor p.2
    (unitMark p) _ (mark_moves p) hm (mark_sq hL p).summable (sq_of_agrees hx), Auxiliary77.pairing]
  refine tsum_congr fun A => ?_
  change blockOp hL p (uVec hL p) A * conj (sqrtWeight L p.1 A * unitMark p A.1) = _
  by_cases hA : w L p.1 A = 0
  · simp [sqrtWeight, hA]
  · change Agrees p _ (blockOp hL p (uVec hL p)) at hx
    rw [← hx A hA, map_mul, Complex.conj_ofReal, ← sqrtWeight_mul_self]
    ring

private theorem residual {L : ℕ} (hL : 1 ≤ L) (p : Point L) (a : ℝ) :
    ‖blockOp hL p - a • projOp hL p‖ ≤ 2 * ‖(perpOp hL p).comp (blockOp hL p)‖ +
      ‖clusterInner L p.1 (unitMark p) (block L p.1 (unitMark p)) - (a : ℂ)‖ := by
  let B := blockOp hL p
  let P := projOp hL p
  let Q := perpOp hL p
  let z := inner ℂ (uVec hL p) (B (uVec hL p))
  have hp : ‖P‖ = 1 := by simp [P, projOp, uVec_norm]
  have hQ : adjoint Q = Q := by simp [Q, perpOp, projOp, adjoint_id]
  have hr : ‖B.comp Q‖ = ‖Q.comp B‖ := by
    rw [← adjoint.norm_map (Q.comp B), adjoint_comp, hQ, adjoint_block]
  have hPBP : P.comp (B.comp P) = z • P := by
    unfold P projOp
    rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp_rankOne]
  have hdecomp : B - a • P = Q.comp B + P.comp (B.comp Q) + (z - (a : ℂ)) • P := by
    have he : (z - (a : ℂ)) • P = z • P - a • P := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [smul_apply, sub_apply, _root_.sub_smul, Complex.coe_smul]
      rfl
    rw [he, ← hPBP]
    change B - a • P = (ContinuousLinearMap.id ℂ _ - P).comp B +
      P.comp (B.comp (ContinuousLinearMap.id ℂ _ - P)) + _
    rw [sub_comp, id_comp, comp_sub, comp_id, comp_sub]
    abel
  rw [← inner_block hL p]
  change ‖B - a • P‖ ≤ 2 * ‖Q.comp B‖ + ‖z - (a : ℂ)‖
  rw [hdecomp, two_mul]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add le_rfl ((P.opNorm_comp_le _).trans_eq (by rw [hp, one_mul, hr]))))
    ((opNorm_smul_le _ _).trans_eq (by rw [hp, mul_one])))

-- uniform control of the profile error at every frequency.
private theorem strict_of_error {L : ℕ} (hL : 1 ≤ L) (p : Point L) {R : ℝ}
    (hR : 0 < R) (hcut : (1 / (1 + R ^ 2 / 12)) ^ 2 < 1 / 1000)
    (herr : ∀ k, F22.operatorProfileError L p.1 k ≤ ENNReal.ofReal (1 / 200)) :
    (⨆ k, F22.clusterOperatorNorm L p.1 k
        (fun f => perp (p.1,k) (block L p.1 (perp (p.1,k) f)))) < 1 / 16 ∧
      (⨆ k, ⨆ (_ : R ≤ torusFreqNorm k * corrLength L p.1),
        F22.clusterOperatorNorm L p.1 k (block L p.1)) < 1 / 100 := by
  have hq (q : Point L) : ‖perpOp hL q‖ ≤ 2 := by
    have hp : ‖projOp hL q‖ = 1 := by simp [projOp, uVec_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [hp]
    linarith only [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H Shape)]
  have compressed (q : Point L) (B : H Shape →L[ℂ] H Shape) :
      ‖(perpOp hL q).comp (B.comp (perpOp hL q))‖ ≤ 4 * ‖B‖ := by
    calc
      _ ≤ ‖perpOp hL q‖ * (‖B‖ * ‖perpOp hL q‖) :=
        ((perpOp hL q).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (B.opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 2 * (‖B‖ * 2) := by gcongr; exacts [hq q, hq q]
      _ = _ := by ring
  have rank_killed (q : Point L) (a : ℝ) :
      (perpOp hL q).comp ((blockOp hL q - a • projOp hL q).comp (perpOp hL q)) =
      (perpOp hL q).comp ((blockOp hL q).comp (perpOp hL q)) := by
    have hi : (projOp hL q).comp (projOp hL q) = projOp hL q := by
      simp [projOp, InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, uVec_norm]
    have hzero : (projOp hL q).comp (perpOp hL q) = 0 := by
      rw [perpOp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hi, sub_self]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, hzero, smul_zero, sub_zero]
  have hbnd (k : Freq) :
      ‖blockOp hL (p.1,k) -
        (F22.psiAtFrequency L p.1 k ^ 2) • projOp hL (p.1,k)‖ ≤ 1 / 200 := by
    have h := herr k
    unfold F22.operatorProfileError at h
    rw [norm_error hL (p.1,k), ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  have cut (n : ℕ) (hn : 0 < n) : (1 / (n : ℝ≥0∞)) = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal (1 / 50)) (iSup_le fun k => ?_) (by
    rw [show (16 : ℝ≥0∞) = (↑(16 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num),
    lt_of_le_of_lt (b := ENNReal.ofReal (3 / 500)) (iSup_le fun k => iSup_le fun hk => ?_) (by
    rw [show (100 : ℝ≥0∞) = (↑(100 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)⟩
  · rw [norm_both hL (p.1,k), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← rank_killed (p.1,k) (F22.psiAtFrequency L p.1 k ^ 2)]
    exact (compressed _ _).trans (by linarith only [hbnd k])
  · rw [norm_block hL (p.1,k), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    let a := F22.psiAtFrequency L p.1 k ^ 2
    have hn : ‖a • projOp hL (p.1,k)‖ ≤ a := by
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
        simp [a, projOp, uVec_norm, Real.norm_of_nonneg (sq_nonneg _)])
    have he := norm_le_norm_sub_add (blockOp hL (p.1,k)) (a • projOp hL (p.1,k))
    have hψ := profile_le (p.1,k) hR hk
    linarith only [he, hn, hbnd k, hcut, hψ]

private theorem low_error {L : ℕ} (hL : 1 ≤ L) (p : Point L) {ε : ℝ} (hε : 0 < ε)
    (hl : F22.clusterOperatorNorm L p.1 p.2 (fun f => perp p (block L p.1 f)) ≤ ENNReal.ofReal ε)
    (ha : ‖clusterInner L p.1 (unitMark p) (block L p.1 (unitMark p)) -
      ((F22.psiAtFrequency L p.1 p.2 ^ 2 : ℝ) : ℂ)‖ ≤ 7 * ε) :
    F22.operatorProfileError L p.1 p.2 ≤ ENNReal.ofReal (10 * ε) := by
  rw [norm_left hL p, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at hl
  rw [F22.operatorProfileError, norm_error hL p, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (residual hL p _).trans (by linarith only [hl, ha, hε])

private theorem high_error {L : ℕ} (hL : 1 ≤ L) (p : Point L) {ε : ℝ} (hε : 0 < ε)
    (hl : F22.clusterOperatorNorm L p.1 p.2 (block L p.1) ≤ ENNReal.ofReal ε)
    (ha : F22.psiAtFrequency L p.1 p.2 ^ 2 ≤ ε) :
    F22.operatorProfileError L p.1 p.2 ≤ ENNReal.ofReal (10 * ε) := by
  rw [norm_block hL p, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at hl
  rw [F22.operatorProfileError, norm_error hL p, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_sub_le ..).trans ((add_le_add hl (opNorm_smul_le _ _)).trans ?_)
  simp only [projOp, InnerProductSpace.norm_rankOne, uVec_norm, mul_one,
    Real.norm_of_nonneg (sq_nonneg _)]
  linarith

private theorem entry_sigma {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) :
    EntrySigmaFourthMoment (272 * |K 2|) L := by
  intro b hb h₀ h₁
  obtain ⟨hG, -, -, -, -, hstep, hm, -⟩ := hist.2 b hb h₀ h₁
  refine ⟨(Auxiliary1098.spatialSeries hL hb 4).2.1, (Auxiliary1098.sigmaBound hL hb hstep 4 (by norm_num)).trans ?_⟩
  apply (div_le_iff₀ (by linarith only [hG] : 0 < flowG L b)).mpr
  have h : twoPointMoment L b 4 ≤ |K 2| * corrLength L b ^ 4 :=
    (hm 2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.sqrt_nonneg _) _))
  exact le_trans (by linarith only [h] :
    _ ≤ 272 * |K 2| * corrLength L b ^ 4 * (1 / 2)) (by gcongr)

private theorem rayleigh_eq {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Freq) (hφ : 0 < phi L β k) :
    markRayleigh L β k = ((F22.scalarAttachmentRatio L β k * phi L β k : ℝ) : ℂ) := by
  obtain ⟨-, hω, hr⟩ := sigma_transform_eq_rayleigh hb k
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hφ.ne')
  rw [← hr, ← hω, ← Auxiliary460.sigma_transform_real, ← Complex.ofReal_mul]
  unfold F22.scalarAttachmentRatio
  congr 1
  field_simp

private theorem scalar_close {x φ ε a : ℝ} (hφ : 0 < φ) (hφ₁ : φ ≤ 1)
    (hε : ε ≤ 1 / 2) (hi : |φ⁻¹ - 1 - x ^ 2 / 12| ≤ ε) (ha : |a - 1| ≤ ε) :
    |(a * φ) ^ 2 - ((1 + x ^ 2 / 12)⁻¹) ^ 2| ≤ 6 * ε := by
  let ψ := (1 + x ^ 2 / 12)⁻¹
  have hψ : 0 < ψ := by unfold ψ; positivity
  have hψ₁ : ψ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hc : |ψ - φ| ≤ ε := by
    have he : ψ - φ = (φ⁻¹ - 1 - x ^ 2 / 12) * φ * ψ := by
      unfold ψ
      field_simp
      ring
    rw [he, abs_mul, abs_mul, abs_of_pos hφ, abs_of_pos hψ]
    exact (mul_le_of_le_one_right (by positivity) hψ₁).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hφ₁).trans hi)
  have haφ : |a * φ - φ| ≤ ε := by
    rw [← sub_one_mul, abs_mul, abs_of_pos hφ]
    exact (mul_le_of_le_one_right (abs_nonneg _) hφ₁).trans ha
  have hd : |a * φ - ψ| ≤ 2 * ε := by
    rw [abs_sub_comm ψ φ] at hc
    linarith only [abs_sub_le (a * φ) φ ψ, hc, haφ]
  have hs : |a * φ + ψ| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [hψ, hψ₁, hε, (abs_le.mp hd).1, (abs_le.mp hd).2]
  change |(a * φ) ^ 2 - ψ ^ 2| ≤ _
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hs hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem parallel_close {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Freq)
    {D m ε : ℝ} (hD : 0 < D) (hm : 0 < m) (hε : ε ≤ 1 / 2)
    (hd : 0 < flowLambda L β)
    (hsmall : (flowLambda L β + D * flowLambda L β ^ (3 / 5 : ℝ)) / m ≤ ε)
    (hlo : m ≤ phi L β k)
    (hi : |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤ ε)
    (ha : |F22.scalarAttachmentRatio L β k - 1| ≤ ε)
    (hvar : markVariance L β k ≤ ENNReal.ofReal (flowLambda L β))
    (hmass : boundaryMass L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (3 / 5 : ℝ)))
    (hray : ‖clusterInner L β (normalizedMark L β k)
        (block L β (normalizedMark L β k)) - markRayleigh L β k ^ 2‖ ≤
      ((markVariance L β k).toReal + (boundaryMass L β).toReal) / phi L β k) :
    ‖clusterInner L β (normalizedMark L β k) (block L β (normalizedMark L β k)) -
      ((F22.psiAtFrequency L β k ^ 2 : ℝ) : ℂ)‖ ≤ 7 * ε := by
  have hφ := hm.trans_le hlo
  have h₁ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq (ENNReal.toReal_ofReal hd.le)
  have h₂ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have he := hray.trans ((div_le_div₀ (by positivity) (add_le_add h₁ h₂) hm hlo).trans hsmall)
  rw [show 7 * ε = ε + 6 * ε by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (markRayleigh L β k ^ 2) _).trans
    (add_le_add he ?_)
  rw [rayleigh_eq hβ k hφ, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, F22.psiAtFrequency, Auxiliary460.psi_eq]
  exact scalar_close hφ (phi_bounds hL hβ k).2.1 hε hi ha

private theorem phi_lower {x φ R ε : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2 * R)
    (hφ : 0 < φ) (hε : ε ≤ 1 / 2) (hi : |φ⁻¹ - 1 - x ^ 2 / 12| ≤ ε) :
    (2 + (2 * R) ^ 2 / 12)⁻¹ ≤ φ := by
  have hu : φ⁻¹ ≤ 2 + (2 * R) ^ 2 / 12 := by
    linarith only [hε, (abs_le.mp hi).2, pow_le_pow_left₀ hx hx' 2]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hφ) hu

private theorem scalar_bounds {d R S A x ε : ℝ} (hd : 0 < d) (hd₁ : d < 1)
    (hR : 1 ≤ R) (hS : 0 < S) (hA : A ≤ S) (hx : x ≤ 2 * R)
    (hi : S * (2 * R) ^ 4 * Real.sqrt d ≤ ε)
    (ha : S * (2 * R) ^ 4 * d * Real.log (1 / d) ≤ ε) :
    A * (max 1 x) ^ 4 * Real.sqrt d ≤ ε ∧
    A * (max 1 x) ^ 4 * d * Real.log (1 / d) ≤ ε := by
  have hl : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd).mpr hd₁)
  have hx' : max 1 x ≤ 2 * R := max_le (by linarith) hx
  have hh := mul_le_mul hA (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hx' 4)
    (by positivity) hS.le
  exact ⟨(mul_le_mul_of_nonneg_right hh (by positivity)).trans hi,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd.le) hl.le).trans ha⟩

private theorem choose_window {C ε R₀ : ℝ} (hε : 0 < ε) :
    ∃ H > (0 : ℝ), ∃ R ≥ (1 : ℝ), C * Real.exp (-H / 2) < ε ^ 2 ∧
      R₀ ≤ R * Real.exp (-H / 2) / 2 ∧ (1 / (1 + R ^ 2 / 12)) ^ 2 ≤ ε := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  obtain ⟨x, hx, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  let H := 2 * x
  let R := max 1 (max (2 * R₀ / Real.exp (-H / 2)) (12 / ε))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨H, by unfold H; positivity, R, hR, ?_, ?_, ?_⟩
  · rwa [show -H / 2 = -x by unfold H; ring]
  · have h : 2 * R₀ / Real.exp (-H / 2) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [(div_le_iff₀ (Real.exp_pos _)).mp h]
  · have h : 12 / ε ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hpos : 0 < 1 + R ^ 2 / 12 := by positivity
    have hb : 1 / (1 + R ^ 2 / 12) ≤ 1 := one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_right (by positivity)) |>.trans_eq (by norm_num)
    rw [sq (1 / _)]
    refine (mul_le_of_le_one_right (by positivity) hb).trans ((div_le_iff₀ hpos).mpr ?_)
    have hle : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
    linarith only [hε, (div_le_iff₀ hε).mp h, mul_le_mul_of_nonneg_left hle hε.le]

private theorem window_geometry {X Y r h H : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r)
    (h₀ : 0 ≤ h) (hh : h ≤ H) (hξ : |Y / (X * Real.exp (-h)) - 1| ≤ 1 / 2) :
    r * Real.sqrt X * Real.exp (-H / 2) / 2 ≤ r * Real.sqrt Y ∧
    r * Real.sqrt Y ≤ 2 * (r * Real.sqrt X) := by
  have hx : 0 < X := hX.lt_of_ne fun he => by rw [← he] at hξ; norm_num at hξ
  have hp : 0 < X * Real.exp (-h) := by positivity
  have hlo : 1 / 2 ≤ Y / (X * Real.exp (-h)) := by linarith only [(abs_le.mp hξ).1]
  have hhi : Y / (X * Real.exp (-h)) ≤ 2 := by linarith only [(abs_le.mp hξ).2]
  have hl : Real.sqrt X * Real.exp (-H / 2) / 2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hX, sq (Real.exp _), ← Real.exp_add,
      show -H / 2 + -H / 2 = -H by ring]
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh)) hX
    linarith only [hp, hm, (le_div_iff₀ hp).mp hlo]
  have hu : Real.sqrt Y ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow, Real.sq_sqrt hX]
    have hle := mul_le_of_le_one_right hX (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₀))
    exact ⟨by positivity, by linarith only [hX, hle, (div_le_iff₀ hp).mp hhi]⟩
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hr]
  · linarith only [mul_le_mul_of_nonneg_left hu hr]

private theorem thresholds {C ε H : ℝ} (hε : 0 < ε) (hc : C * Real.exp (-H / 2) < ε ^ 2)
    (S R D c m Cw : ℝ) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d < η →
      d < 1 ∧ H ≤ Real.log (1 / d) / 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 ∧
      2 * R ≤ 4 * d ^ (-(1 / 128 : ℝ)) ∧
      S * (2 * R) ^ 4 * Real.sqrt d ≤ ε ∧ S * (2 * R) ^ 4 * d * Real.log (1 / d) ≤ ε ∧
      (d + D * d ^ (3 / 5 : ℝ)) / m ≤ ε ∧
      C * Real.exp (-H / 2) + C * Real.exp (4 * H) *
        (Real.sqrt (1 / c ^ 3) * d ^ (1 / 16 : ℝ) + D * d ^ (1 / 8 : ℝ)) +
        C / m * (8 * D * d ^ (1 / 8 : ℝ)) ≤ ε ^ 2 := by
  have hp (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hw (A : ℝ) : Tendsto (fun d : ℝ => A * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul A).neg
  have hi := hx.sqrt.const_mul (S * (2 * R) ^ 4)
  simp only [Real.sqrt_zero, mul_zero] at hi
  have hr := (hx.add ((hp (3 / 5) (by norm_num)).const_mul D)).div_const m
  simp only [mul_zero, add_zero, zero_div] at hr
  have h₈ := hp (1 / 8) (by norm_num)
  have he := (((((hp (1 / 16) (by norm_num)).const_mul (Real.sqrt (1 / c ^ 3))).add
    (h₈.const_mul D)).const_mul (C * Real.exp (4 * H))).const_add (C * Real.exp (-H / 2))).add
      ((h₈.const_mul (8 * D)).const_mul (C / m))
  simp only [mul_zero, add_zero] at he
  have ht := (tendsto_rpow_neg_nhdsGT_zero (show -(1 / 128 : ℝ) < 0 by norm_num))
  have hev := (hx.eventually (gt_mem_nhds zero_lt_one)).and
    ((Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-2 * H))).and
    (((hw Cw).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    ((ht.eventually (eventually_ge_atTop (R / 2))).and
    ((hi.eventually (ge_mem_nhds hε)).and
    (((hw (S * (2 * R) ^ 4)).eventually (ge_mem_nhds hε)).and
    ((hr.eventually (ge_mem_nhds hε)).and (he.eventually (ge_mem_nhds hc))))))))
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨η, hη, fun d hd hηd => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, hs⟩ := hsub (show d ∈ Set.Ioo 0 η from ⟨hd, hηd⟩)
  refine ⟨h₁, ?_, h₃, ?_, hs⟩
  · rw [one_div, Real.log_inv]
    linarith only [h₂]
  · change R / 2 ≤ d ^ (-(1 / 128 : ℝ)) at h₄
    linarith only [h₄]

private theorem transport_small {c d G C D H b I m u ε : ℝ} {x : ℝ≥0∞}
    (hc : 0 < c) (hd : 0 < d) (hd₁ : d < 1) (hC : 0 < C) (hD : 0 < D)
    (hG : c * d ^ (0.287 : ℝ) ≤ G) (hm : 0 < m) (hu : m ≤ u) (hε : 0 < ε)
    (hb : b ≤ D * G * d ^ (1 / 8 : ℝ))
    (hI : I ≤ 2 * (4 * D * G * d ^ (1 / 8 : ℝ)))
    (hsmall : C * Real.exp (-H / 2) + C * Real.exp (4 * H) *
        (Real.sqrt (1 / c ^ 3) * d ^ (1 / 16 : ℝ) + D * d ^ (1 / 8 : ℝ)) +
        C / m * (8 * D * d ^ (1 / 8 : ℝ)) ≤ ε ^ 2)
    (hx : x ^ 2 ≤ ENNReal.ofReal (C * Real.exp (-H / 2) +
      C * Real.exp (4 * H) * (Real.sqrt (d / G ^ 3) + b / G) + C / (u * G) * I)) :
    x ≤ ENNReal.ofReal ε := by
  have hG₀ : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hu₀ := hm.trans_le hu
  have hb' : b / G ≤ D * d ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hG₀).mpr (by rwa [mul_right_comm D])
  have hi : C / (u * G) * I ≤ C / m * (8 * D * d ^ (1 / 8 : ℝ)) := by
    calc
      _ ≤ C / (u * G) * (2 * (4 * D * G * d ^ (1 / 8 : ℝ))) := by gcongr
      _ = C / u * (8 * D * d ^ (1 / 8 : ℝ)) := by field_simp; ring
      _ ≤ _ := by gcongr
  apply Auxiliary435.of_sq_le
  refine hx.trans ?_
  rw [← ENNReal.ofReal_pow hε.le]
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (Auxiliary435.root_error hc hd hd₁.le hG) hb') (by positivity))) hi).trans hsmall

private theorem shorten {L : ℕ} {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {H : ℝ} (hH : 0 < H)
    (hlen : H ≤ flowTime L t - flowTime L s) :
    ∃ b : ℝ≥0, s ≤ b ∧ b < t ∧ flowTime L t - flowTime L b = H := by
  have hc : ContinuousOn (flowTime L) (Set.Icc (s : ℝ) t) := by
    intro x hx
    have hx₀ := (NNReal.coe_pos.mpr hs).trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxc⟩).continuousAt.log
      (chiReal_pos hxc).ne').continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (NNReal.coe_le_coe.mpr hst) hc
    (show flowTime L t - H ∈ Set.Icc (flowTime L s) (flowTime L t) from
      ⟨by linarith, sub_le_self _ hH.le⟩)
  refine ⟨⟨x, s.coe_nonneg.trans hx.1⟩, hx.1, NNReal.coe_lt_coe.mp (hx.2.lt_of_ne ?_), ?_⟩
  · intro h
    rw [h] at he
    linarith
  · change flowTime L t - flowTime L x = H
    linarith

end Auxiliary1191
end Z6

end
