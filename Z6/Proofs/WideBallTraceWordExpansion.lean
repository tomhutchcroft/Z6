module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.StoppedScaleWindow
import all Z6.Proofs.WideBallTraceWordExpansionAux

/-! # Rank-one expansion on the wide ball. -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2974.WideBallTraceWordExpansion
open Auxiliary1208
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}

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
  unfold psi F22.psiAtFrequency; rw [Auxiliary460.psi_eq]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
private theorem ordinary_err (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {d : ℝ} (hd : 0 ≤ d) (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal d)
    (a : ℝ≥0∞) {M : Shape → ℂ} {D : ℝ} (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) :
    Op L β θ (mask L β a M (ordinaryBlock L β θ - rk L β θ (psi L β θ))) (D*d) := by
  have hk := act_bdd hL hb θ zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  rw [act_zero] at hk
  apply error_op hL hb hk (b := 1) (fun _ => by simp) (bare_coef hL hb θ) _ hd _ hD hm
  intro v hv Q u
  have hx := profile_square hL hb₀ hb θ hd hp (Q v) ⟨cut_cov a hv.1, (cut_le a v).trans_lt hv.2⟩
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
private theorem bounds (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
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
      refine ⟨(ordinary_err hL hb₀ hb (by positivity) hp a hi' hi).mono ?_, ?_⟩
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
      Auxiliary170.halfPow (energy L β (K i)) ≤ ENNReal.ofReal (D i * b i) :=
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

private noncomputable abbrev W (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ) (J : Finset (Fin m))
    (t : Fin m → ℕ → ℝ≥0) (θ : Freq) (S : Finset (Fin m)) (j : Fin m) :=
  factor L β θ (ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ))) (flowLambda L β ^ (-1/28800:ℝ))
    (a j) (b j) (t j) (j ∈ J) (j ∈ S)
private theorem word_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {C X : ℝ} (hC : 2 ≤ C) (hx : 1 ≤ X) (hg : 1 / flowG L β^2 ≤ X * flowLambda L β^(-0.574:ℝ))
    (h0 : Op L β 0 (mask L β (ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ))) (fun _ => 1)
      (ordinaryBlock L β 0)) 2) (θ : Freq) (hθ : θ ∈ ball L β)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*flowLambda L β^(1/288:ℝ)))
    (hm : Compression L β θ (ENNReal.ofReal (flowLambda L β^(1/100:ℝ))) (C*flowLambda L β^(1/576:ℝ)))
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (t : Fin m → ℕ → ℝ≥0) (hr : 4*(∑ j, (a j + b j))+1408 ≤ 2*m) (hJ : J.card ≤ 3)
    (ht : ∀ j n, t j n ≤ 1) (hout : ∀ j ∉ J, ∀ n, t j n = 1) (S : Finset (Fin m)) :
    Summable (terms L β (W L β a b J t θ S)) ∧ (S ∈ (Finset.univ \ J).powerset → S.Nonempty →
      ‖∑' A, terms L β (W L β a b J t θ S) A‖ₑ ≤ ENNReal.ofReal
        ((2*C)^m * (24^4+X^2*2^7) * flowLambda L β^(1/576 - (∑ j, (a j+b j) : ℕ)/ (28800:ℝ)) * major L β θ)) := by
  let d := flowLambda L β; let R := d^(-1/28800:ℝ); let e := d^(1/576:ℝ); let U := X*d^(-0.574:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hx
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num))
  have hc : 0 ≤ C := by linarith
  have hh := cyclic hb θ (by omega : 2 ≤ m) (W L β a b J t θ S) (fun j => basic hL hb θ _ hR _ _ _ (ht j) _ _)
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
    unfold e d; rw [← Real.rpow_mul_natCast hd.le]; norm_num; exact hp
  let D j := 2*C*R^(a j+b j)
  refine (hh.2 P S hP hs D e U (psi L β θ) (fun j => by unfold D; positivity) he he1 hu (sq_nonneg _) (psi_le ..) ?_).trans ?_
  · intro i
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
    have hi := bounds hL hb₀ hb h0 hC hR he he1 hu hg hp' hm (a i) (b i) (t i) (ht i)
      (i ∈ J) (i ∈ S) (fun hi => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hi)).2) (hout i)
    by_cases h : i ∈ S <;> simpa only [W,h,ite_true,ite_false] using hi
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (decay (X:=X) hξ hd hd1 θ hθ)
    (Finset.prod_nonneg (s := Finset.univ) (f := D) fun i _ => by unfold D; positivity)).trans_eq ?_
  simp only [D, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_pow_eq_pow_sum,R,d]
  rw [← Real.rpow_mul_natCast hd.le, show (1/576 - (↑(∑ j, (a j+b j) : ℕ):ℝ)/28800) =
    (-1/28800:ℝ) * ↑(∑ j, (a j+b j) : ℕ) + 1/576 by ring,Real.rpow_add hd]; ring
omit [NeZero m] in
private theorem integrate (hξ : 0 < corrLength L β) (J : Finset (Fin m)) {F : ℝ} (hF : 0 ≤ F) (g : Finset (Fin m) → Freq → ℝ≥0∞)
    (hg : ∀ S ∈ (Finset.univ \ J).powerset, S.Nonempty → ∀ θ ∈ ball L β, g S θ ≤ ENNReal.ofReal (F * major L β θ)) :
    (∑ S ∈ (Finset.univ \ J).powerset.erase ∅, ∫⁻ θ in ball L β, g S θ ∂nuMeasure L β) ≤ ENNReal.ofReal (2^m * F * 12^6) := by
  let D := (Finset.univ \ J).powerset.erase ∅
  have hc : D.card ≤ 2^m := (Finset.card_le_card (Finset.erase_subset ..)).trans (by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) (by simpa using Finset.card_le_univ (Finset.univ \ J)))
  refine le_trans (b := ∑ _S ∈ D, ENNReal.ofReal F * ENNReal.ofReal (12^6)) (Finset.sum_le_sum ?_) ?_
  · intro S hS
    obtain ⟨he,hs⟩ := Finset.mem_erase.mp hS
    refine le_trans ?_ (mul_le_mul_right ((setLIntegral_le_lintegral (ball L β) _).trans (major_integral hξ)) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_le (Auxiliary386.freq_cont.measurable.mul_const _) measurable_const)
    intro θ hθ; rw [← ENNReal.ofReal_mul hF]; exact hg S hs (Finset.nonempty_iff_ne_empty.mpr he) θ hθ
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hF,
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact_mod_cast hc)

end Z6.Auxiliary2974.WideBallTraceWordExpansion

namespace Z6
open Auxiliary2974.WideBallTraceWordExpansion Auxiliary1208

set_option linter.unusedVariables false in
theorem wide_ball_trace_word_expansion_alt_of_inputs
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_compressed_two_frequency_marked_kernel : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C₀ * b) ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v)
    (h_capped_alternating_trace_exterior : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
      (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := C₀ * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ))
    (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        (∀ θ ∈ ball, ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => B v A - ((profilePsi (w θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A)
            ≤ ENNReal.ofReal ((C₀ * lam ^ (1 / 288 : ℝ)) ^ 2) * sq v) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let choices := (Finset.univ \ J).powerset
          let H := fun θ j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A * actual θ j A C else 0
          let word := fun θ (S : Finset (Fin m)) j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A *
              (if j ∈ S then actual θ j A C - lead θ j A C else lead θ j A C) else 0
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧
            (∀ S ∈ choices, Summable (wordTerm (word θ S))) ∧
            tr (H θ) = ∑ S ∈ choices, tr (word θ S)) ∧
          (∑ S ∈ choices.erase ∅, ∫⁻ θ in ball, ‖tr (word θ S)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (1 / 576 - (n : ℝ) / 28800)) := by
  obtain ⟨τ₁, hτ₁, hcomp⟩ := h_compressed_two_frequency_marked_kernel Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, hext⟩ := h_capped_alternating_trace_exterior m _ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨A, hA, n, ha⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook Cop
    Cprofile Cmark Cform
  obtain ⟨B, hB, NB, hB'⟩ := hcomp τe hτe (hτe'.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, _, _, NE, hE⟩ := hext τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨c, hc, _, _, _, _, _, _, Ns, hscale⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  let C := 2 + A + B; let X := 1 + (c ^ 2)⁻¹
  have hC : 2 ≤ C := by unfold C; linarith
  have hC₀ : 0 < C := by linarith
  have hX : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  let F := (2 * C) ^ m * (24 ^ 4 + X ^ 2 * 2 ^ 7)
  let U := 2 ^ m * F * 12 ^ 6
  obtain ⟨Nj, hj, hNj⟩ := Auxiliary265.exists_entryJ_small c₀ (min 1 ((1 / C) ^ 576)) (by positivity)
  refine ⟨max C U, lt_max_of_lt_left hC₀, max (max n NB) (max NE (max Ns Nj)), ?_⟩
  intro L hL T hstand β hb hs ht Sh prob Z term block lam Ω cap good mark wordTerm tr w sq B' u ball
  simp only [max_le_iff] at hL
  obtain ⟨⟨hn, hb'⟩, he, hsc, hj'⟩ := hL
  have hist : EntryHistory L δ M c₀ K K' T := hstand.1
  have hop : EntryOperatorProfiles Cb CopAbs Klook Cop L := hstand.2.2.2.2.1
  have hcyc : EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
    intro x hb hs hx
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hi⟩ := hstand.2.2.2.2.2.2.2 x hb hs hx
    exact ⟨ha, hb, hc, hd, he, hf, hg, fun j hj => hi j (hj.trans (Nat.zero_le _))⟩
  have h1 := hj.trans hj'
  obtain ⟨hhalf, hla⟩ := Auxiliary269.lambda_le_of_stopped h1 hist hb hs ht
  obtain ⟨-, hd, hξ, -⟩ := Auxiliary269.stopped_facts h1 hb hhalf
  have hb₀ : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hhalf)
  obtain ⟨hd1, hdc⟩ := le_min_iff.mp (hla.trans (hNj L hj'))
  have hp θ (hθ : θ ∈ ball) : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * lam ^ (1 / 288 : ℝ)) := by
    refine (ha L hn T hist hop hcyc β hb hs ht θ ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (show A ≤ C by unfold C; linarith) (by positivity)))
    rw [← neg_div]; exact le_trans hθ (le_mul_of_one_le_left (by positivity) (by norm_num))
  constructor
  · intro θ hθ v hv
    exact profile_square h1 hb₀ hb θ (by positivity)
      ((hp θ hθ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C U) (by positivity)))) v hv
  intro a b J test n hab hn hr hJ htJ htest hout scalar actual lead choices H word
  have hG := ((hscale L hsc T hist).2.2 β hb (by linarith only [hs,Auxiliary269.one_le_entryS0 h1]) ht).2.2.2.1
  have hg : 1 / flowG L β ^ 2 ≤ X * lam ^ (-0.574 : ℝ) := by
    rw [one_div]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hG 2)).trans ?_
    rw [mul_pow,mul_inv,← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hcomp θ (hθ : θ ∈ ball) : Compression L β θ (ENNReal.ofReal (lam ^ (1/100:ℝ))) (C*lam^(1/576:ℝ)) := by
    have hh : torusFreqNorm θ * corrLength L β ≤ 2*Ω :=
      le_trans hθ (le_mul_of_one_le_left (by unfold Ω lam; positivity) (by norm_num))
    intro f d hf hbf v hv
    refine ((hB' L hb' T hstand β hb hs ht).2 θ θ hh hh f d hf hbf v hv).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    change (B * d)^2 * lam^(1/288:ℝ) ≤ _
    rw [mul_right_comm C, mul_pow (C * d),← Real.rpow_mul_natCast hd.le]
    norm_num; gcongr; unfold C; linarith
  have h0 := zero_op h1 hb (a := ENNReal.ofReal (lam ^ (1/100:ℝ))) (by
    have hCsmall : C * lam ^ (1/576:ℝ) ≤ 1 := by
      rw [mul_comm, ← le_div_iff₀ hC₀]
      refine (Real.rpow_le_rpow hd.le hdc (by norm_num : (0:ℝ) ≤ 1/576)).trans_eq ?_
      rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    intro f d hf hbf v hv
    refine (hcomp 0 (by simp [ball, torusFreqNorm]; positivity) f d hf hbf v hv).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hCsmall d.coe_nonneg) 2)) _)
  have heq (θ : Freq) (S : Finset (Fin m)) : word θ S = W L β a b J test θ S := by
    funext j A D
    have ha' : act L β θ (flowLambda L β ^ (-1/28800:ℝ)) (b j) (test j) = actual θ j :=
      funext fun X => funext fun Y => cappedBlock_eq h1 hb cap (b j) (test j) (htest j) θ X Y
    simp only [word,lead,W,factor,mask,sandwich,target,psi,Auxiliary727.psi_eq,ha']
    split_ifs <;> rfl
  have hw θ hθ S := word_bound h1 hb₀ hb hξ hd hd1 hC hX hg h0 θ hθ (hp θ hθ) (hcomp θ hθ) a b J test hr hJ htest hout S
  constructor
  · intro θ hθ
    have hs' (S) (_ : S ∈ choices) : Summable (wordTerm (word θ S)) := by rw [heq]; exact (hw θ hθ S).1
    refine ⟨(hE L he T hstand β hb hs ht a b J test hab hn hr hJ htJ htest hout).2.1 θ, hs',
      expand J (H θ) (word θ ∅) (word θ) ?_ ?_ hs'⟩
    · intro j hj; funext A D; simp [H,word,lead,hj]
    · intro S j A D; simp only [H,word,Finset.notMem_empty,ite_false]; split_ifs <;> ring
  let r := lam ^ (1/576 - (n:ℝ)/28800)
  refine (integrate hξ J (F:=F*r) (by unfold F r lam; positivity) (fun S θ => ‖tr (word θ S)‖ₑ) ?_).trans ?_
  · intro S hS hs θ hθ; rw [heq]; exact (hw θ hθ S).2 hS hs
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (show 2^m*(F*r)*12^6 = U*r by unfold U; ring))
    (mul_le_mul_of_nonneg_right (le_max_right C U) (by unfold r lam; positivity))

end Z6
end
