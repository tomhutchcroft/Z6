module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.PhiBounds
import all Z6.Proofs.WideBallTraceWordExpansionOnHistoryOfInputsAux
import all Z6.Proofs.WideBallTraceWordExpansionOnHistoryOfInputsAux2

/-! # Wide-ball trace word expansion on the history window: operator layer -/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2720
open Auxiliary1208
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}

private theorem size_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) :
    sq L β (fun A => f A * g A) ≤ ENNReal.ofReal (b ^ 2) * sq L β g := by
  rw [sq_sum hβ, sq_sum hβ, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm, eNorm_mul, mul_pow, ENNReal.ofReal_pow hb]
  have hA : ‖f A.1‖ₑ ≤ ENNReal.ofReal b := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf A)
  gcongr

private theorem mark_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    sq L β (normalizedMark L β θ) ≤ 1 := by
  rcases (Auxiliary265.nsq_fourierMark hβ θ).2.eq_or_lt with h | h
  · simp [Auxiliary265.normalizedMark_eq, ← h, volumeBiased]
  · exact (Auxiliary265.nsq_normalizedMark hβ θ h).le

private theorem mark_cov {L : ℕ} {β : ℝ≥0} (θ : Freq) : IsCovariant θ (normalizedMark L β θ) := by
  intro A hA z
  have h := Auxiliary265.isCovariant_fourierMark (θ := θ) A hA z
  simp only [normalizedMark, h]
  ring

private noncomputable abbrev cut (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (f : Mark) : Mark :=
  fun A => if boundaryOverlapWeight L β A ≤ a then f A else 0

private theorem cut_le {L : ℕ} {β : ℝ≥0} (a : ℝ≥0∞) (f : Mark) : sq L β (cut L β a f) ≤ sq L β f := by
  apply Auxiliary265.volumeBiased_mono'
  intro A
  by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp [cut, h]

private theorem cut_cov {L : ℕ} {β : ℝ≥0} (a : ℝ≥0∞) {θ : Freq} {f : Mark} (hf : IsCovariant θ f) :
    IsCovariant θ (cut L β a f) := by
  intro A hA z
  have he : boundaryOverlapWeight L β (z +ᵥ A) = boundaryOverlapWeight L β A := by
    simp only [boundaryOverlapWeight, translationClass_vadd]
  simp only [cut, he, hf A hA z]
  by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp only [h, ite_true, ite_false, mul_zero]

private theorem inner_cut {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) {f g : Mark} (hf : sq L β f < ⊤) (hg : sq L β g < ⊤) :
    clusterInner L β f (cut L β a g) = clusterInner L β (cut L β a f) g := by
  rw [inner_sum hβ hf ((cut_le a g).trans_lt hg), inner_sum hβ ((cut_le a f).trans_lt hf) hg]
  exact tsum_congr fun A => by by_cases h : boundaryOverlapWeight L β A.1 ≤ a <;> simp [cut, h]

private noncomputable abbrev mass (A : Set Site) : ℝ≥0∞ := A.encard
private noncomputable abbrev row (L : ℕ) (A : Finset Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : clustersOff A ω, mass B * mergeRate L A B

private theorem mark_zero (A : Set Site) (h : A.Finite) (hne : A.Nonempty) :
    fourierMark 0 A = 1 := by
  classical
  obtain ⟨s, rfl⟩ := h.exists_finset_coe
  have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.coe_nonempty.mp hne).card_pos.ne'
  simp [fourierMark, mFourier, hn]

private theorem row_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∫⁻ ω, row L A ω ∂percolationMeasure L β) ≠ ⊤ := by
  rw [show (∫⁻ ω, row L A ω ∂percolationMeasure L β) = attachMoment L β A 1 from
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hβ).ne)
    (Auxiliary49.attachMoment_one_le hL β A)

private noncomputable abbrev weighted (L : ℕ) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) (B : Set Site) :=
  (mass B |>.toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) * fourierMark θ B

private theorem row_at_zero (L : ℕ) (A : Finset Site) (ω : Bond → Bool)
    (h : row L A ω ≠ ⊤) :
    (∑' B : clustersOff A ω, weighted L 0 A B) = ((row L A ω).toReal : ℂ) := by
  let w (B : clustersOff A ω) := mass B * mergeRate L A B
  change _ = ((∑' B, w B).toReal : ℂ)
  rw [ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h (le_tsum w B)), Complex.ofReal_tsum]
  refine tsum_congr fun B => ?_
  by_cases hf : B.1.Finite
  · have hn : B.1.Nonempty := by
      obtain ⟨x, _, hx⟩ := B.2
      exact ⟨x, hx ▸ mem_cluster_self _ _⟩
    simp [weighted, w, mark_zero B hf hn, ENNReal.toReal_mul]
  · simp [weighted, w, mass, Set.Infinite.encard_eq hf, ENNReal.toReal_mul]

private theorem contact_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    contactOperator L β (fourierMark 0) A = (attachRate L β 1 A : ℂ) := by
  have hm := (Auxiliary57.measurable_exterior_first_rate L A).aemeasurable (μ := percolationMeasure L β)
  have ha := ae_lt_top' hm (row_finite hL hβ A)
  rw [contactOperator, finLift_coe, integral_congr_ae (ha.mono (fun ω h => row_at_zero L A ω h.ne)),
    integral_complex_ofReal, integral_toReal hm ha, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment,
    attachRate, volumeMoment_one, ← chiReal_coe, mul_right_comm (flowG L β)]
  push_cast
  ring

private theorem zero_rayleigh {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    markRayleigh L β 0 = 1 := by
  have hφ : phi L β 0 = 1 := by
    rw [Auxiliary23.phi_eq_tsum hβ 0]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, Complex.one_re, mul_one]
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe]
    exact div_self (Auxiliary140.chi_pos hβ).ne'
  rw [markRayleigh, hφ, Complex.ofReal_one, div_one, volumeBiasedComplex]
  trans (volumeBiasedReal L β (finLift (attachRate L β 1)) : ℂ)
  · rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [(ae_encard_cluster_ne_top hβ).mono fun _ h =>
      Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h)] with ω hf
    rw [mark_zero _ hf ⟨0, mem_cluster_self ω 0⟩]
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    rw [← hs, finLift_coe, contact_zero hL hβ]
    simp
  · rw [(marked_attachment_means hL hβ).2.2, Complex.ofReal_one]

private def Op (L : ℕ) (β : ℝ≥0) (θ : Freq) (K : Kernel) (r : ℝ) : Prop :=
  ∀ v, ShapeCovariant θ v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) →
    squareSize (wt L β) v < ⊤ → squareSize (wt L β) (Auxiliary77.operate (wt L β) K v) ≤ ENNReal.ofReal r ^ 2 * squareSize (wt L β) v
private def Bdd (K : Kernel) : Prop := ∃ D ≥ (0 : ℝ), ∀ A C, ‖K A C‖ ≤ D
private def Cov (θ : Freq) (K : Kernel) := ∀ A z C, K (shiftShape A z) C = mFourier z θ * K A C
private noncomputable abbrev energy (L : ℕ) (β : ℝ≥0) (K : Kernel) := kernelEnergy (wt L β) K
private noncomputable abbrev rk (L : ℕ) (β : ℝ≥0) (θ : Freq) (c : ℂ) : Kernel :=
  fun A C => c * normalizedMark L β θ A.val * conj (normalizedMark L β θ C.val)
private noncomputable abbrev cm (L : ℕ) (β : ℝ≥0) (R : ℝ) (k : ℕ) (A : Finset Site) : ℂ :=
  if k = 0 ∨ normalizedVolume L β A ≤ R then (normalizedVolume L β A : ℂ)^k else 0
private noncomputable abbrev act (L : ℕ) (β : ℝ≥0) (θ : Freq) (R : ℝ) (k : ℕ) (t : ℕ → ℝ≥0) :=
  weightedBlock L β θ (capWeight L β R k) t
private noncomputable abbrev mask (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (M : Shape → ℂ) :=
  sandwich (fun A => boundaryOverlapWeight L β A.1 ≤ a) M
private theorem cm_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (A : Shape) : ‖cm L β R k A.val‖ ≤ R^k :=
  by simpa only [cm, capWeight_cast] using (capWeight_norm (L := L) (β := β) hR k A)
private theorem real_prob (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Shape) :
    ENNReal.ofReal (wt L β A) = prob L β A := ENNReal.ofReal_toReal (Auxiliary1208.prob_ne_top hb A)
private theorem from_energy {θ : Freq} {K : Kernel} {d : ℝ} (h : energy L β K ≤ ENNReal.ofReal d ^ 2) : Op L β θ K d := by
  intro v _ _ _; refine le_trans ?_ (mul_le_mul_left h _)
  simp only [energy, kernelEnergy, squareSize, mul_assoc, ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun A => by
    rw [mul_assoc]
    exact mul_le_mul_right (Auxiliary120.row_sq_le (wt L β) (fun _ => ENNReal.toReal_nonneg) (K A) v) _
private theorem rank_energy (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (c : ℂ) :
    energy L β (rk L β θ c) ≤ ‖c‖ₑ ^ 2 := by
  have h := mark_fin hb θ
  refine le_trans (b := ‖c‖ₑ^2 * (Auxiliary1208.sq L β (normalizedMark L β θ))^2) ?_
    (mul_le_of_le_one_right' (pow_le_one' h _))
  rw [sq_sum hb, pow_two (∑' _, _), ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  simp only [rk, eNorm_mul, Auxiliary140.enorm_conj, real_prob hb, mul_pow]
  exact le_of_eq (by ac_rfl)
private theorem mask_energy {M : Shape → ℂ} {d : ℝ} (_hd : 0 ≤ d) (hm : ∀ A, ‖M A‖ ≤ d)
    (a : ℝ≥0∞) (K : Kernel) : energy L β (mask L β a M K) ≤ ENNReal.ofReal d ^ 2 * energy L β K := by
  unfold energy kernelEnergy; simp only [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => tsum_le_tsum fun C => ?_
  rw [mul_left_comm, ← mul_pow]
  apply mul_le_mul_right; apply pow_le_pow_left'
  unfold mask sandwich; split_ifs
  · rw [eNorm_mul, ← ofReal_norm (M _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hm _)) _
  · simp
private theorem row_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) {K : Kernel} (h : Bdd K)
    {v : Shape → ℂ} (hv : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) (A : Shape) : Summable fun C => (wt L β C : ℂ) * K A C * v C := by
  obtain ⟨R,hR,hr⟩ := h; obtain ⟨N,_,hn⟩ := hv
  refine Summable.of_norm_bounded (((shapeWeight_sum hb).summable.mul_right R).mul_right N) ?_
  intro C; simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ wt L β C from ENNReal.toReal_nonneg)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hr A C) ENNReal.toReal_nonneg) (hn C) (norm_nonneg _)
    (mul_nonneg ENNReal.toReal_nonneg hR)
private theorem rk_bdd (L : ℕ) (β : ℝ≥0) (θ : Freq) (c : ℂ) : Bdd (rk L β θ c) := by
  let r := 1 / Real.sqrt (phi L β θ)
  have hu (A : Shape) : ‖normalizedMark L β θ A.val‖ ≤ r := by
    rw [normalizedMark, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le ..) (Real.sqrt_nonneg _)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  refine ⟨‖c‖ * r * r, by positivity, fun A C => ?_⟩
  simp only [rk, norm_mul, Complex.norm_conj]
  gcongr <;> exact hu _
private theorem Bdd.sub {K H : Kernel} (h : Bdd K) (g : Bdd H) : Bdd (K-H) := by
  obtain ⟨d,hd,h⟩ := h; obtain ⟨e,he,g⟩ := g
  exact ⟨d+e, add_nonneg hd he, fun A C => (norm_sub_le ..).trans (add_le_add (h A C) (g A C))⟩
private theorem Op.mono {θ : Freq} {K : Kernel} {d e : ℝ} (h : Op L β θ K d) (hde : d ≤ e) :
    Op L β θ K e := fun v hv n s => (h v hv n s).trans (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hde) _) _)
private theorem Op.diff (hb : (β : ℝ≥0∞) < criticalIntensity L) {θ : Freq} {K H : Kernel}
    {d : ℝ} (_hd : 0 ≤ d) (hk : Bdd K) (hh : Bdd H) (a : Op L β θ K d) (b : Op L β θ H d) : Op L β θ (K-H) (2*d) := by
  intro v hv hn hs
  have he : Auxiliary77.operate (wt L β) (K-H) v = fun A =>
      Auxiliary77.operate (wt L β) K v A - Auxiliary77.operate (wt L β) H v A :=
    funext fun A => Auxiliary120.operate_sub _ _ K H A (row_sum hb hk hn A) (row_sum hb hh hn A)
  rw [he, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine (Auxiliary120.square_sub _ _ _).trans ((add_le_add (mul_le_mul_right (a v hv hn hs) _)
    (mul_le_mul_right (b v hv hn hs) _)).trans_eq ?_)
  ring
private theorem act_bdd (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ 1) : Bdd (act L β θ R k t) := by
  refine ⟨R^k / flowG L β ^ 2, by positivity, fun A C => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ R^k / flowG L β ^ 2), ofReal_norm]
  exact weightedBlock_norm_le hL hb θ _ (pow_nonneg hR _) (capWeight_le hR _) _ ht A C
private theorem act_zero (L : ℕ) (β : ℝ≥0) (θ : Freq) (R : ℝ) : act L β θ R 0 (fun _ => 1) = ordinaryBlock L β θ := by
  have h : capWeight L β R 0 = fun _ => 1 := by funext A; simp [capWeight, Auxiliary170.volumeMark]
  rw [act, h]
private theorem act_coef (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (R : ℝ) (k : ℕ) :
    act L β θ R k (fun _ => 1) = coef L β θ (finLift (cm L β R k)) := by
  funext A C
  simp only [act, cappedBlock_eq hL hb R k _ (fun _ => le_rfl), NNReal.coe_one, Complex.ofReal_one,
    mul_one, coef, tsum_div_const]
private theorem bare_coef (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ordinaryBlock L β θ = coef L β θ (fun _ => 1) := by
  funext A C
  simp only [ordinaryBlock, weightedBlock, coef]
  congr 1
  exact tsum_congr fun z => congrArg (mFourier z θ * ·) (ordinary_coeff hL hb A (shiftShape C z))
private theorem error_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {a : ℝ≥0∞} {K : Kernel} (hk : Bdd K) {f : Mark} {b : ℝ≥0} (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) (he : K = coef L β θ f)
    (c : ℂ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ v ∈ clusterHilbert L β θ, let Q := cut L β a
      let u := normalizedMark L β θ
      Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
        c * Q u A * clusterInner L β (Q u) v) ≤ ENNReal.ofReal (d^2) * Auxiliary1208.sq L β v)
    {M : Shape → ℂ} {D : ℝ} (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) : Op L β θ (mask L β a M (K - rk L β θ c)) (D*d) := by
  intro v hv hn hs
  let V := liftShape v; let Q := cut L β a; let u := normalizedMark L β θ
  have hvf : Auxiliary1208.sq L β V < ⊤ := (liftShape_square hb v).trans_lt hs
  have hvq := (cut_le a V).trans_lt hvf
  let g (A : Shape) := Q V A.val
  have hgn : ∃ N ≥ (0 : ℝ), ∀ A, ‖g A‖ ≤ N := by
    obtain ⟨N,hN,hn⟩ := hn
    refine ⟨N,hN,fun A => ?_⟩
    simp only [g,Q,cut,V,liftShape_apply]; split_ifs <;> simp [hn,hN]
  let F := markedBlock L β (fun _ E _ _ => f E) (Q V)
  let Y := fun A => Q F A - c * Q u A * clusterInner L β (Q u) V
  have hy : Auxiliary1208.sq L β Y ≤ ENNReal.ofReal (d^2) * Auxiliary1208.sq L β V := h V ⟨liftShape_covariant hv,hvf⟩
  let w := wt L β
  have hx (A : Shape) : Auxiliary77.operate w (mask L β a M (K-rk L β θ c)) v A = M A * Y A.val := by
    have hr : Auxiliary77.operate w (rk L β θ c) g A = c * u A.val * clusterInner L β (Q u) V := by
      have hu := (mark_fin hb θ).trans_lt ENNReal.one_lt_top
      rw [← inner_cut hb a hu hvf, inner_sum hb hu hvq, ← tsum_mul_left]
      exact tsum_congr fun C => by dsimp only [rk, w,wt,g,Q,u]; ring
    have hF : Auxiliary77.operate w K g A = F A.val := by
      rw [he]; exact (block_sum hL hb hf (cut_cov a (liftShape_covariant hv)) hvq A).symm
    by_cases ha : boundaryOverlapWeight L β A.val ≤ a
    · have hh : Auxiliary77.operate w (mask L β a M (K-rk L β θ c)) v A = M A * Auxiliary77.operate w (K-rk L β θ c) g A := by
        rw [Auxiliary77.operate, Auxiliary77.operate, ← tsum_mul_left]
        refine tsum_congr fun C => ?_
        simp only [mask,sandwich,ha,true_and,g,Q,cut,V,liftShape_apply]
        split_ifs <;> simp; ring
      rw [hh, show Auxiliary77.operate w (K-rk L β θ c) g A = _ from
        Auxiliary120.operate_sub w g K _ A (row_sum hb hk hgn A) (row_sum hb (rk_bdd ..) hgn A), hF, hr]
      simp [Y,Q,cut,ha]
    · simp [Auxiliary77.operate,mask,sandwich,ha,Y,Q,cut]
  rw [ENNReal.ofReal_mul hD,mul_pow,mul_assoc]
  rw [ENNReal.ofReal_pow hd, show Auxiliary1208.sq L β V = squareSize w v from liftShape_square hb v] at hy
  refine (square_le w _ (fun A => Y A.val) hD (fun A => by rw [hx,norm_mul]; gcongr; exact hm _)).trans ?_
  rw [sq_sum hb] at hy
  exact mul_le_mul_right (by simpa only [squareSize, w, real_prob hb] using hy) _
private theorem psi_le (L : ℕ) (β : ℝ≥0) (θ : Freq) : psi L β θ ≤ 1 := by
  unfold psi F22.psiAtFrequency; rw [psi_eq]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
private theorem ordinary_err (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {d : ℝ} (hd : 0 ≤ d) (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal d)
    (a : ℝ≥0∞) {M : Shape → ℂ} {D : ℝ} (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) :
    Op L β θ (mask L β a M (ordinaryBlock L β θ - rk L β θ (psi L β θ))) (D*d) := by
  have hk := act_bdd hL hb θ zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  rw [act_zero] at hk
  apply error_op hL hb hk (b := 1) (fun _ => by simp) (bare_coef hL hb θ) _ hd _ hD hm
  intro v hv Q u
  have hx := profile_square hb θ hd hp (Q v) ⟨cut_cov a hv.1, (cut_le a v).trans_lt hv.2⟩
  rw [← Auxiliary727.psi_eq] at hx
  refine le_trans ?_ (hx.trans (mul_le_mul_right (cut_le a v) _))
  apply Auxiliary265.volumeBiased_mono'; intro A
  rw [← inner_cut hb a ((mark_fin hb θ).trans_lt ENNReal.one_lt_top) hv.2]
  by_cases h : boundaryOverlapWeight L β A ≤ a
  · simp only [Q, cut, h, ite_true, markProjection, psi, u]
    rw [mul_assoc, mul_comm (normalizedMark ..)]
  · simp [Q, cut, h]
private noncomputable abbrev scalar (L : ℕ) (β : ℝ≥0) (θ : Freq) (R : ℝ) (k : ℕ) :=
  ∑' A : Shape, (wt L β A : ℂ) * conj (normalizedMark L β θ A.1) * cm L β R k A.1 * normalizedMark L β θ A.1
private noncomputable abbrev target (L : ℕ) (β : ℝ≥0) (θ : Freq) (R : ℝ) (k : ℕ) :=
  rk L β θ (if k = 0 then (psi L β θ : ℂ) else markRayleigh L β θ ^ 2 * scalar L β θ R k)
private def Compression (L : ℕ) (β : ℝ≥0) (θ : Freq) (a : ℝ≥0∞) (d : ℝ) :=
  ∀ (f : Mark) (b : ℝ≥0), IsCovariant (θ - θ) f → (∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ b) →
    ∀ v ∈ clusterHilbert L β θ, let Q := cut L β a
      let u := normalizedMark L β θ
      let s := markRayleigh L β θ * markRayleigh L β θ * clusterInner L β u (fun E => f E * u E)
      Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
        s * Q u A * clusterInner L β (Q u) v) ≤ ENNReal.ofReal ((d*b)^2) * Auxiliary1208.sq L β v
private theorem Bdd.masked {K : Kernel} (h : Bdd K) (a : ℝ≥0∞) {M : Shape → ℂ} {D : ℝ}
    (hd : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) : Bdd (mask L β a M K) := by
  obtain ⟨E,he,hh⟩ := h
  refine ⟨D*E,by positivity,fun A B => ?_⟩
  unfold mask sandwich; split_ifs
  · rw [norm_mul]; exact mul_le_mul (hm A) (hh A B) (norm_nonneg _) hd
  · rw [norm_zero]; positivity
private theorem zero_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {a : ℝ≥0∞}
    (hp : Compression L β 0 a 1) : Op L β 0 (mask L β a (fun _ => 1) (ordinaryBlock L β 0)) 2 := by
  let B := ordinaryBlock L β 0; let R := rk L β 0 1
  let K := mask L β a (fun _ => 1) B; let H := mask L β a (fun _ => 1) R
  have hk' : Bdd B := by simpa only [act_zero, B] using act_bdd hL hb 0 zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  have hbdd : Bdd H := (rk_bdd ..).masked a zero_le_one (fun _ => by simp)
  have he : Op L β 0 (K-H) 1 := by
    have hφ := (phi_bounds hL hb (0 : Freq)).2.2.1.trans_le (phi_bounds hL hb (0 : Freq)).2.2.2
    have h := error_op hL hb hk' (b := 1) (f := fun _ => 1) (fun _ => by simp) (bare_coef hL hb 0)
      1 zero_le_one (a := a) ?_ (M := fun _ => 1) zero_le_one (fun _ => by simp)
    · convert h using 1
      · funext A C; simp only [K, H, B, R, mask, sandwich, Pi.sub_apply]; split_ifs <;> simp
      · simp
    intro v hv Q u
    simpa only [one_mul, mul_one, NNReal.coe_one, zero_rayleigh hL hb,
      Auxiliary265.inner_normalizedMark_self hb 0 hφ] using
      hp (fun _ => 1) 1 (fun A hA z => by simp [mFourier_zero_at]) (fun _ _ => by simp) v hv
  have hr : Op L β 0 H 1 := from_energy (by
    dsimp only [H]
    exact (mask_energy zero_le_one (fun _ => by simp) a R).trans
      (by simpa [R] using rank_energy hb 0 (1 : ℂ)))
  intro v hv hn hs
  have hadd := Auxiliary120.square_add (wt L β) (Auxiliary77.operate (wt L β) (K-H) v) (Auxiliary77.operate (wt L β) H v)
  have hx A : Auxiliary77.operate (wt L β) (K-H) v A + Auxiliary77.operate (wt L β) H v A = Auxiliary77.operate (wt L β) K v A := by
    rw [show Auxiliary77.operate (wt L β) (K-H) v A = _ from Auxiliary120.operate_sub _ _ K H A
      (row_sum hb (hk'.masked a zero_le_one (fun _ => by simp)) hn A) (row_sum hb hbdd hn A), sub_add_cancel]
  simp only [hx] at hadd
  exact hadd.trans ((add_le_add (mul_le_mul_right (he v hv hn hs) _) (mul_le_mul_right (hr v hv hn hs) _)).trans_eq
    (by rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; ring))
private theorem marked_err (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) {a : ℝ≥0∞} (hp : Compression L β θ a d)
    (k : ℕ) (hk : k ≠ 0) {M : Shape → ℂ} {D : ℝ} (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) :
    Op L β θ (mask L β a M (act L β θ R k (fun _ => 1) - target L β θ R k)) (D*(d*R^k)) := by
  let f := finLift (cm L β R k); let b : ℝ≥0 := ⟨R^k, pow_nonneg hR _⟩
  have hf (A : Shape) : ‖f A.1‖ ≤ (b : ℝ) := by rw [show f A.1 = _ from finLift_coe _ _]; exact cm_le hR k A
  have hc : IsCovariant (θ-θ) f := by
    intro A hA z
    rw [sub_self, mFourier_zero_at, one_mul, ← hA.coe_toFinset, ← Finset.coe_vadd_finset]
    simp only [f,finLift_coe,cm,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,Finset.card_vadd_finset]
  let u := normalizedMark L β θ
  have hu := (mark_fin hb θ).trans_lt ENNReal.one_lt_top
  have hs : scalar L β θ R k = clusterInner L β u (fun E => f E * u E) := by
    rw [inner_sum hb hu ((size_bound hb b.coe_nonneg hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))]
    refine tsum_congr fun A => ?_
    simp only [wt,f,finLift_coe,mul_assoc]
  simp only [target,ite_eq_right hk,hs,pow_two]
  exact error_op hL hb (act_bdd hL hb θ hR k (fun _ => 1) (fun _ => le_rfl)) hf
    (act_coef hL hb θ R k) _ (mul_nonneg hd b.coe_nonneg) (hp f b hc (fun A h => hf ⟨A,h⟩)) hD hm
private theorem en_diff {K H : Kernel} {d : ℝ} (hk : energy L β K ≤ ENNReal.ofReal d^2)
    (hh : energy L β H ≤ ENNReal.ofReal d^2) : energy L β (K-H) ≤ ENNReal.ofReal (2*d)^2 := by
  refine le_trans (b := 2 * energy L β K + 2 * energy L β H) ?_
    ((add_le_add (mul_le_mul_right hk _) (mul_le_mul_right hh _)).trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring))
  let w := wt L β
  have eq (F : Kernel) : energy L β F = ∑' A, ENNReal.ofReal (w A) * Auxiliary120.square w (F A) := by
    simp only [energy,kernelEnergy,Auxiliary120.square,mul_assoc,ENNReal.tsum_mul_left,w]
  rw [eq,eq,eq,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm,mul_left_comm 2,← mul_add]
  exact mul_le_mul_right (Auxiliary120.square_sub w (K A) (H A)) _
private theorem bare_energy (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    energy L β (ordinaryBlock L β θ) ≤ ENNReal.ofReal (1 / flowG L β^2)^2 := by
  have hp := prob_total hb
  have h (A C : Shape) : ‖ordinaryBlock L β θ A C‖ₑ ≤ ENNReal.ofReal (1 / flowG L β^2) :=
    weightedBlock_norm_le hL hb θ _ zero_le_one (fun _ => by simp) _ (fun _ => le_rfl) A C
  unfold energy kernelEnergy; simp only [real_prob hb]
  refine (tsum_le_tsum fun A => tsum_le_tsum fun C => mul_le_mul_right (pow_le_pow_left' (h A C) 2) _).trans_eq ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,hp,one_mul]
private theorem actual_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (a : ℝ≥0∞) (h0 : Op L β 0 (mask L β a (fun _ => 1) (ordinaryBlock L β 0)) 2)
    {R : ℝ} (hR : 0 ≤ R) (i k : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    Op L β θ (mask L β a (fun A => cm L β R i A.val) (act L β θ R k t)) (2 * R^(i+k)) := by
  rw [show 2 * R^(i+k) = R^i * (R^k * 2) by rw [pow_add]; ring]
  intro v hv hn hs
  rw [ENNReal.ofReal_mul (pow_nonneg hR i), ENNReal.ofReal_mul (pow_nonneg hR k)]
  let K := mask L β a (fun _ => 1) (act L β θ R k t)
  have he : mask L β a (fun A => cm L β R i A.val) (act L β θ R k t) =
      mask L β a (fun A => cm L β R i A.val) K := by
    funext A C
    simp only [K, mask, sandwich]
    split_ifs <;> simp
  rw [he]
  refine sandwich_square _ (good_shift L β a) _ K (pow_nonneg hR i) (cm_le hR i) ?_ v hv hn hs
  rintro u hu ⟨N,hN,hn⟩ hs
  exact marked_square hL hb θ _ h0 _ (pow_nonneg hR _) (capWeight_le hR _) _ ht u hu hN hn hs
private noncomputable abbrev factor (L : ℕ) (β : ℝ≥0) (θ : Freq) (a : ℝ≥0∞) (R : ℝ)
    (i k : ℕ) (t : ℕ → ℝ≥0) (j s : Prop) : Kernel :=
  let A := act L β θ R k t
  let B := if j then A else target L β θ R k
  mask L β a (fun X => cm L β R i X.val) (if s then A-B else B)
private theorem basic (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (a : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) (i k : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (j s : Prop) :
    Bdd (factor L β θ a R i k t j s) ∧ Cov θ (factor L β θ a R i k t j s) := by
  constructor
  · apply Bdd.masked _ a (pow_nonneg hR _) (cm_le hR i)
    have h := act_bdd hL hb θ hR k t ht
    have g : Bdd (target L β θ R k) := rk_bdd ..
    split_ifs <;> first | exact h | exact g | exact h.sub h | exact h.sub g
  intro A z C
  have he := weightedBlock_shift L β θ _ (capWeight_shift L β R k) t A C z 0
  rw [show shiftShape C 0 = C from Subtype.ext (zero_vadd ..), sub_zero] at he
  have hc : cm L β R i (shiftShape A z).val = cm L β R i A.val := by
    simp [cm,shiftShape,normalizedVolume]
  have hu : normalizedMark L β θ (shiftShape A z).val = mFourier z θ * normalizedMark L β θ A.val := by
    rw [shiftShape,Finset.coe_vadd_finset]; exact mark_cov θ _ A.1.finite_toSet z
  unfold factor
  split_ifs <;> simp only [mask,sandwich,good_shift,hc,Pi.sub_apply,act,he,target,rk,hu] <;> split_ifs <;> ring
private noncomputable abbrev rate (e : ℝ) (p s : Prop) := if s then (if p then e^2 else e) else 1
private theorem bounds (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {a : ℝ≥0∞} (h0 : Op L β 0 (mask L β a (fun _ => 1) (ordinaryBlock L β 0)) 2) {C R e U : ℝ}
    (hC : 2 ≤ C) (hR : 0 ≤ R) (he : 0 ≤ e) (he1 : e ≤ 1) (hu : 1 ≤ U) (hg : 1 / flowG L β^2 ≤ U)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*e^2)) (hm : Compression L β θ a (C*e))
    (i k : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (j s : Prop) (hs : s → ¬j) (hj : ¬j → ∀ n, t n = 1) :
    let K := factor L β θ a R i k t j s
    let D := 2*C*R^(i+k)
    Op L β θ K (D * rate e (k = 0 ∧ ¬j) s) ∧
    (k = 0 ∧ ¬j → energy L β K ≤ ENNReal.ofReal (D * if s then U else psi L β θ)^2) := by
  have hc : 0 ≤ C := by linarith
  let M (A : Shape) := cm L β R i A.val
  have hi : ∀ A, ‖M A‖ ≤ R^i := cm_le hR i
  have hi' := pow_nonneg hR i
  have ha := actual_op hL hb θ a h0 hR i k t ht
  by_cases hj' : j
  · simp only [factor,hj',ite_true,ite_eq_right (mt hs (not_not.mpr hj')),rate,not_true_eq_false,
      and_false, false_implies, and_true,mul_one]
    exact ha.mono (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR _))
  obtain rfl : t = fun _ => 1 := funext (hj hj')
  simp only [factor,rate,hj',ite_false,not_false_eq_true,and_true]
  by_cases hk : k = 0
  · subst k
    simp only [act_zero, target, ite_true, Nat.add_zero,true_implies]
    have hr := rank_energy hb θ (psi L β θ)
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
    have hscale (r : ℝ) (hr' : 0 ≤ r) : R^i*r ≤ 2*C*R^i*r :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hi' (by linarith)) hr'
    by_cases h : s
    · simp only [ite_eq_left h]
      refine ⟨(ordinary_err hL hb (by positivity) hp a hi' hi).mono ?_, ?_⟩
      · nlinarith only [show 0 ≤ C * R^i * e^2 by positivity]
      · refine (mask_energy hi' hi a _).trans ((mul_le_mul_right (en_diff
          ((bare_energy hL hb θ).trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hg) _))
          (hr.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((psi_le ..).trans hu)) _))) _).trans ?_)
        rw [← mul_pow, ← ENNReal.ofReal_mul hi']
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by
          have := mul_nonneg hi' (zero_le_one.trans hu); nlinarith only [this,mul_le_mul_of_nonneg_right hC this])) _
    · simp only [ite_eq_right h,mul_one]
      have hr' := (mask_energy (L := L) (β := β) hi' hi a _).trans (mul_le_mul_right hr _)
      rw [← mul_pow, ← ENNReal.ofReal_mul hi'] at hr'
      have hl := hr'.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hscale _ (sq_nonneg _))) _)
      exact ⟨(from_energy hl).mono (mul_le_of_le_one_right (by positivity) (psi_le ..)),hl⟩
  simp only [hk,ite_false,false_implies,and_true]
  have hE := marked_err hL hb (mul_nonneg hc he) hR hm k hk hi' hi
  by_cases h : s
  · rw [ite_eq_left h,ite_eq_left h]
    exact hE.mono (by rw [pow_add]; nlinarith only [show 0 ≤ C*e*R^i*R^k by positivity])
  rw [ite_eq_right h,ite_eq_right h,mul_one]
  have hE' := hE.mono (show R^i * (C*e*R^k) ≤ C*R^(i+k) by
    rw [pow_add]; nlinarith only [mul_le_mul_of_nonneg_left he1 (show 0 ≤ C*R^i*R^k by positivity)])
  have hK := act_bdd hL hb θ hR k _ (fun _ => le_rfl)
  have hz := Op.diff hb (by positivity : 0 ≤ C*R^(i+k))
    (hK.masked a hi' hi) ((hK.sub (rk_bdd ..)).masked a hi' hi)
    (ha.mono (mul_le_mul_of_nonneg_right hC (pow_nonneg hR _))) hE'
  rw [mul_assoc]; convert hz using 1
  funext A B
  simp only [mask,sandwich,Pi.sub_apply,M,target,hk,ite_false]
  split_ifs <;> ring
private theorem adjacent (S : Finset (Fin m)) (h : m < 2*S.card) : ∃ j ∈ S, j+1 ∈ S := by
  by_contra! hn
  have hsub : S.image (· + 1) ⊆ Sᶜ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_compl.mpr (hn i hi)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_left_injective 1)] at hh
  have hc := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hc; omega
private theorem choose_cut (P S : Finset (Fin m)) (hp : m + 698 ≤ 2*P.card) (hs : S.Nonempty)
    {e U y : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hu : 1 ≤ U) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ j ∈ P, j+1 ∈ P ∧ (if j+1 ∈ S then U else y) * (if j ∈ S then U else y) *
      (∏ i ∈ (Finset.univ.erase j).erase (j+1), rate e (i ∈ P) (i ∈ S)) ≤ y^2*e + U^2*(e^2)^347 := by
  let r (i : Fin m) := rate e (i ∈ P) (i ∈ S)
  have he2 := pow_le_of_le_one he he1 (by decide : 2 ≠ 0)
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1 := by dsimp [r,rate]; split_ifs <;> constructor <;> first | positivity | linarith
  by_cases h : m < 2*(P \ S).card
  · obtain ⟨j,hj,hj'⟩ := adjacent _ h
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hj',hn'⟩ := Finset.mem_sdiff.mp hj'
    refine ⟨j,hj,hj',?_⟩
    rw [ite_eq_right hn,ite_eq_right hn',← pow_two]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    obtain ⟨k,hk⟩ := hs
    have ht : k ∈ (Finset.univ.erase j).erase (j+1) := by
      simp [show k ≠ j by rintro rfl; contradiction, show k ≠ j+1 by rintro rfl; contradiction]
    change (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i) ≤ e
    rw [← Finset.mul_prod_erase _ _ ht]
    refine (mul_le_of_le_one_right (hr k).1 (Finset.prod_le_one₀ (fun i _ => (hr i).1) (fun i _ => (hr i).2))).trans ?_
    dsimp [r,rate]; rw [ite_eq_left hk]; split_ifs <;> linarith
  obtain ⟨j,hj,hj'⟩ := adjacent P (by omega)
  refine ⟨j,hj,hj',?_⟩
  let I := (Finset.univ.erase j).erase (j+1); let E := I.filter fun i => i ∈ P ∩ S
  have hc : 347 ≤ E.card := by
    have hx : E = ((P ∩ S).erase j).erase (j+1) := by ext; simp [I,E,and_assoc]
    rw [hx]
    have hh := Finset.card_sdiff_add_card_inter P S
    simp only [Finset.card_erase_eq_ite]
    split_ifs <;> omega
  have ht : (∏ i ∈ I, r i) ≤ (e^2)^347 := by
    refine le_trans ?_ (pow_le_pow_of_le_one (sq_nonneg e) (he2.trans he1) hc)
    rw [show (e^2)^E.card = ∏ i ∈ E, e^2 by simp, Finset.prod_filter]
    refine Finset.prod_le_prod₀ (fun i _ => (hr i).1) fun i _ => ?_
    by_cases hi : i ∈ P ∩ S
    · simp [r,rate,(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2]
    · rw [ite_eq_right hi]; exact (hr i).2
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [pow_two U]
  exact mul_le_mul (by split_ifs <;> gcongr <;> linarith) ht
    (Finset.prod_nonneg fun i _ => (hr i).1) (by positivity)
private theorem cyclic (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (hm : 2 ≤ m)
    (K : Fin m → Kernel) (hk : ∀ i, Bdd (K i) ∧ Cov θ (K i)) :
    Summable (terms L β K) ∧ ∀ (P S : Finset (Fin m)), m+698 ≤ 2*P.card → S.Nonempty →
      ∀ (D : Fin m → ℝ) (e U y : ℝ), (∀ i, 0 ≤ D i) → 0 ≤ e → e ≤ 1 → 1 ≤ U → 0 ≤ y → y ≤ 1 →
      (∀ i, Op L β θ (K i) (D i * rate e (i ∈ P) (i ∈ S)) ∧ (i ∈ P →
        energy L β (K i) ≤ ENNReal.ofReal (D i * if i ∈ S then U else y)^2)) →
      ‖∑' A, terms L β K A‖ₑ ≤ ENNReal.ofReal ((∏ i, D i) * (y^2*e + U^2*(e^2)^347)) := by
  choose B hB h using fun i => (hk i).1
  have hr (i x y) : ‖K i x y‖ ≤ ∑ i, B i := (h i x y).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ _))
  let w := wt L β
  have hn (A) : 0 ≤ w A := ENNReal.toReal_nonneg
  have hw : HasSum w 1 := shapeWeight_sum hb
  refine ⟨(bounded_cycle_summable w hn hw.summable K _ hr).of_norm, ?_⟩
  intro P S hp hs D e U y hD he he1 hu hy hy1 ho
  obtain ⟨j,hj,hj',hcut⟩ := choose_cut P S hp hs he he1 hu hy hy1
  let r i := rate e (i ∈ P) (i ∈ S)
  let b (i : Fin m) := if i ∈ S then U else y
  have hb' i : 0 ≤ b i := by dsimp [b]; split_ifs <;> linarith
  have hc (J H : Kernel) (h : Cov θ J) : Cov θ (kernelCompose w J H) := by
    intro A z C; rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun X => by rw [h]; ring
  have hh (i) (hi : i ∈ P) :
      halfPow (energy L β (K i)) ≤ ENNReal.ofReal (D i * b i) :=
    (ENNReal.rpow_le_rpow ((ho i).2 hi) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
      (by rw [← ENNReal.rpow_natCast_mul]; norm_num [b])
  have hd : j+1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by
    intro hf
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using hf)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this, Finset.mem_univ _⟩
  have hh' := adjacent_trace hm w hn hw (Cov θ) (ShapeCovariant θ) hc (fun _ h C A z => h A z C)
    K (fun i => (hk i).2) _ (Finset.sum_nonneg fun i _ => hB i) hr j
    (fun i => ENNReal.ofReal (D i * r i)) (fun _ => ENNReal.ofReal_ne_top) (fun i => (ho i).1)
    (((ho j).2 hj).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine hh'.trans ((mul_le_mul_left (mul_le_mul' (hh _ hj') (hh _ hj)) _).trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcut (Finset.prod_nonneg fun i _ => hD i)))
  have hr' i : 0 ≤ r i := by dsimp [r,rate]; split_ifs <;> positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hD i) (hr' i)), ← ENNReal.ofReal_mul (mul_nonneg (hD _) (hb' _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hD _) (hb' _)) (mul_nonneg (hD _) (hb' _))),
    Finset.prod_mul_distrib, ← Finset.prod_erase_mul _ D (Finset.mem_univ j), ← Finset.prod_erase_mul _ D hd]
  exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [r,b]; ac_rfl))

private noncomputable abbrev ball (L : ℕ) (β : ℝ≥0) (d : ℝ) := {θ | torusFreqNorm θ * corrLength L β ≤ d ^ (-1/128:ℝ)}
private noncomputable abbrev W (L : ℕ) (β : ℝ≥0) (d : ℝ) (a b : Fin m → ℕ) (J : Finset (Fin m))
    (t : Fin m → ℕ → ℝ≥0) (θ : Freq) (S : Finset (Fin m)) (j : Fin m) :=
  factor L β θ (ENNReal.ofReal (d ^ (1/100:ℝ))) (d ^ (-1/28800:ℝ))
    (a j) (b j) (t j) (j ∈ J) (j ∈ S)
private theorem word_bound (d : ℝ) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hd : 0 < d) (hd1 : d ≤ 1)
    {C X : ℝ} (hC : 2 ≤ C) (hx : 1 ≤ X) (hg : 1 / flowG L β^2 ≤ X * d^(-0.574:ℝ))
    (h0 : Op L β 0 (mask L β (ENNReal.ofReal (d ^ (1/100:ℝ))) (fun _ => 1)
      (ordinaryBlock L β 0)) 2) (θ : Freq) (hθ : θ ∈ ball L β d)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*d^(1/288:ℝ)))
    (hm : Compression L β θ (ENNReal.ofReal (d^(1/100:ℝ))) (C*d^(1/576:ℝ)))
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (t : Fin m → ℕ → ℝ≥0) (hr : 4*(∑ j, (a j + b j))+1408 ≤ 2*m) (hJ : J.card ≤ 3)
    (ht : ∀ j n, t j n ≤ 1) (hout : ∀ j ∉ J, ∀ n, t j n = 1) (S : Finset (Fin m)) :
    Summable (terms L β (W L β d a b J t θ S)) ∧ (S ∈ (Finset.univ \ J).powerset → S.Nonempty →
      ‖∑' A, terms L β (W L β d a b J t θ S) A‖ₑ ≤ ENNReal.ofReal
        ((2*C)^m * (24^4+X^2*2^7) * d^(1/576 - (∑ j, (a j+b j) : ℕ)/ (28800:ℝ)) * major L β θ)) := by
  let R := d^(-1/28800:ℝ); let e := d^(1/576:ℝ); let U := X*d^(-0.574:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hx
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num))
  have hc : 0 ≤ C := by linarith
  have hh := cyclic hb θ (by omega : 2 ≤ m) (W L β d a b J t θ S) (fun j => basic hL hb θ _ hR _ _ _ (ht j) _ _)
  refine ⟨hh.1, fun hS hs => ?_⟩
  let P := Finset.univ.filter fun j => b j = 0 ∧ j ∉ J
  have hP : m+698 ≤ 2*P.card := by
    have heq : Pᶜ = (Finset.univ.filter fun j => b j ≠ 0) ∪ J := by ext j; by_cases h : b j = 0 <;> simp [P,h]
    have h : Pᶜ.card ≤ (∑ j, (a j+b j)) + 3 := by
      rw [heq]; refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ hJ)
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    have hc' := Finset.card_compl_add_card P
    rw [Fintype.card_fin] at hc'; omega
  have hp' : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*e^2) := by
    unfold e; rw [← Real.rpow_mul_natCast hd.le]; norm_num; exact hp
  let D j := 2*C*R^(a j+b j)
  refine (hh.2 P S hP hs D e U (psi L β θ) (fun j => by unfold D; positivity) he he1 hu (sq_nonneg _) (psi_le ..) ?_).trans ?_
  · intro i
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
    have hi := bounds hL hb h0 hC hR he he1 hu hg hp' hm (a i) (b i) (t i) (ht i)
      (i ∈ J) (i ∈ S) (fun hi => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hi)).2) (hout i)
    by_cases h : i ∈ S <;> simpa only [W,h,ite_true,ite_false] using hi
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (decay (X:=X) hξ hd hd1 θ hθ)
    (Finset.prod_nonneg (s := Finset.univ) (f := D) fun i _ => by unfold D; positivity)).trans_eq ?_
  simp only [D, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_pow_eq_pow_sum,R]
  rw [← Real.rpow_mul_natCast hd.le, show (1/576 - (↑(∑ j, (a j+b j) : ℕ):ℝ)/28800) =
    (-1/28800:ℝ) * ↑(∑ j, (a j+b j) : ℕ) + 1/576 by ring,Real.rpow_add hd]; ring
omit [NeZero m] in
private theorem integrate (d : ℝ) (hξ : 0 < corrLength L β) (J : Finset (Fin m)) {F : ℝ} (hF : 0 ≤ F) (g : Finset (Fin m) → Freq → ℝ≥0∞)
    (hg : ∀ S ∈ (Finset.univ \ J).powerset, S.Nonempty → ∀ θ ∈ ball L β d, g S θ ≤ ENNReal.ofReal (F * major L β θ)) :
    (∑ S ∈ (Finset.univ \ J).powerset.erase ∅, ∫⁻ θ in ball L β d, g S θ ∂nuMeasure L β) ≤ ENNReal.ofReal (2^m * F * 12^6) := by
  let D := (Finset.univ \ J).powerset.erase ∅
  have hc : D.card ≤ 2^m := (Finset.card_le_card (Finset.erase_subset ..)).trans (by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) (by simpa using Finset.card_le_univ (Finset.univ \ J)))
  refine le_trans (b := ∑ _S ∈ D, ENNReal.ofReal F * ENNReal.ofReal (12^6)) (Finset.sum_le_sum ?_) ?_
  · intro S hS
    obtain ⟨he,hs⟩ := Finset.mem_erase.mp hS
    refine le_trans ?_ (mul_le_mul_right ((setLIntegral_le_lintegral (ball L β d) _).trans (major_integral hξ)) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_le ((show Continuous torusFreqNorm by unfold torusFreqNorm; fun_prop).measurable.mul_const _) measurable_const)
    intro θ hθ; rw [← ENNReal.ofReal_mul hF]; exact hg S hs (Finset.nonempty_iff_ne_empty.mpr he) θ hθ
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hF,
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact_mod_cast hc)

end Z6.Auxiliary2720
end
