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
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import Z6.Proofs.FourierVarianceThresholds

/-!
# Wide-ball trace word expansion on the history window: first helper layer

The squared form of the operator profile error is proved here directly from the definition of the
operator norm.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2720
open Auxiliary1208

private theorem psi_eq (x : ℝ) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) x)) = (1 + x ^ 2 / 12)⁻¹ := by
  have h : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ = |x| := by
    simp
  change 1 / (1 + ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ ^ 2 / 12) = _
  rw [h, sq_abs, one_div]

private theorem phase_eNorm_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ j ∈ s, a j‖ₑ = ∏ j ∈ s, ‖a j‖ₑ := by
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

private theorem sq_eq_nsq (L : ℕ) (β : ℝ≥0) (g : Mark) : Auxiliary1208.sq L β g = Auxiliary265.nsq L β g := by
  simp only [Auxiliary1208.sq, Auxiliary265.nsq, eNorm_eq_nnNorm]

private theorem sq_scale {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (t : ℝ)
    (ht : 0 ≤ t) (g : Mark) :
    Auxiliary1208.sq L β (fun K => (t : ℂ) * g K) = ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β g := by
  rw [sq_eq_nsq, sq_eq_nsq, Auxiliary265.nsq_const_mul hβ]
  have e : ((‖(t : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal t := by
    rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg ht]
    exact (ENNReal.ofReal_eq_coe_nnreal ht).symm
  rw [e, ENNReal.ofReal_pow ht]

private theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem proj_scale (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (c : ℂ) (f : Mark) :
    markProjection L β θ (fun K => c * f K) = fun A => c * markProjection L β θ f A := by
  funext A
  rw [markProjection, markProjection, Auxiliary265.inner_const_mul_right]
  ring

/-- The error functional, scaled: for a real scale t whose scaled vector has size at most one. -/
private theorem scaled_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Auxiliary1208.Freq) {e : ℝ} (he : 0 ≤ e)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal e)
    (v : Auxiliary1208.Mark) (hv : v ∈ clusterHilbert L β θ) {t : ℝ} (ht : 0 < t)
    (h1 : ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β v ≤ 1) :
    ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
      ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A) ≤
      ENNReal.ofReal (e ^ 2) := by
  set w : Auxiliary1208.Mark := fun K => (t : ℂ) * v K with hw
  have hwc : IsCovariant θ w := by
    intro A hA x
    simp only [hw]
    rw [hv.1 A hA x]; ring
  have hws : Auxiliary1208.sq L β w = ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β v := sq_scale hβ t ht.le v
  have hwf : volumeBiased L β (fun K => (‖w K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    have h : Auxiliary1208.sq L β w < ⊤ := by rw [hws]; exact lt_of_le_of_lt h1 ENNReal.one_lt_top
    simpa only [Auxiliary1208.sq, eNorm_eq_nnNorm] using h
  have hsize : (Auxiliary1208.sq L β w) ^ (1 / 2 : ℝ) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    rw [hws]; exact h1
  have hle : (Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) w A -
      (F22.psiAtFrequency L β θ ^ 2) • markProjection L β θ w A)) ^ (1 / 2 : ℝ) ≤
      F22.operatorProfileError L β θ :=
    le_iSup₂_of_le (f := fun (f : clusterHilbert L β θ) (_ : _ ≤ 1) => _) ⟨w, hwc, hwf⟩ hsize le_rfl
  have hpsi : F22.psiAtFrequency L β θ = profilePsi (Auxiliary727.freq L β θ) := Auxiliary727.psi_eq L β θ
  have hF : (fun A => markedBlock L β (fun _ _ _ _ => 1) w A -
      (F22.psiAtFrequency L β θ ^ 2) • markProjection L β θ w A) = fun A => (t : ℂ) *
        (markedBlock L β (fun _ _ _ _ => 1) v A -
          ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A) := by
    funext A
    rw [hw, Auxiliary265.markedBlock_const_mul, proj_scale, hpsi, Complex.real_smul]
    ring
  rw [hF] at hle
  have h2 := pow_le_pow_left' (hle.trans hp) 2
  rw [half_sq, sq_scale hβ t ht.le] at h2
  rwa [← ENNReal.ofReal_pow he] at h2

private theorem profile_square {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Auxiliary1208.Freq) {e : ℝ} (he : 0 ≤ e)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal e)
    (v : Auxiliary1208.Mark) (hv : v ∈ clusterHilbert L β θ) :
    Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
      ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A) ≤
      ENNReal.ofReal (e ^ 2) * Auxiliary1208.sq L β v := by
  set F : Auxiliary1208.Mark := fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
      ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A with hF
  have hN : Auxiliary1208.sq L β v < ⊤ := by simpa only [Auxiliary1208.sq, eNorm_eq_nnNorm] using hv.2
  set N := (Auxiliary1208.sq L β v).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNv : Auxiliary1208.sq L β v = ENNReal.ofReal N := (ENNReal.ofReal_toReal hN.ne).symm
  have key : ∀ ε : ℝ, 0 < ε → Auxiliary1208.sq L β F ≤ ENNReal.ofReal (e ^ 2 * (N + ε)) := by
    intro ε hε
    have hr : 0 < N + ε := by positivity
    set t := (Real.sqrt (N + ε))⁻¹ with htdef
    have ht : 0 < t := by positivity
    have ht2 : t ^ 2 = (N + ε)⁻¹ := by rw [htdef, inv_pow, Real.sq_sqrt hr.le]
    have h1 : ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β v ≤ 1 := by
      rw [hNv, ← ENNReal.ofReal_mul (by positivity), ht2]
      apply ENNReal.ofReal_le_one.mpr
      rw [inv_mul_le_iff₀ hr]
      linarith
    have h := scaled_bound hβ θ he hp v hv ht h1
    calc Auxiliary1208.sq L β F = ENNReal.ofReal (N + ε) * (ENNReal.ofReal (t ^ 2) * Auxiliary1208.sq L β F) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ht2, mul_inv_cancel₀ hr.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (N + ε) * ENNReal.ofReal (e ^ 2) := mul_le_mul_right h _
      _ = ENNReal.ofReal (e ^ 2 * (N + ε)) := by
          rw [← ENNReal.ofReal_mul hr.le, mul_comm]
  rw [hNv, ← ENNReal.ofReal_mul (sq_nonneg e)]
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hε : 0 < (δ : ℝ) / (e ^ 2 + 1) := by positivity
  refine (key _ hε).trans ?_
  have hle : e ^ 2 * (N + (δ : ℝ) / (e ^ 2 + 1)) ≤ e ^ 2 * N + δ := by
    have : e ^ 2 * ((δ : ℝ) / (e ^ 2 + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [hδ']
    linarith
  calc _ ≤ ENNReal.ofReal (e ^ 2 * N + δ) := ENNReal.ofReal_le_ofReal hle
    _ ≤ ENNReal.ofReal (e ^ 2 * N) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (e ^ 2 * N) + δ := by rw [ENNReal.ofReal_coe_nnreal]

private noncomputable abbrev halfPow (x : ℝ≥0∞) := x ^ (1/2 : ℝ)
private theorem halfSq (x : ℝ≥0∞) : halfPow x ^ 2 = x := by
  rw [halfPow, ← ENNReal.rpow_mul_natCast]; norm_num

private theorem schwarz {X : Type*} (f g : X → ℝ≥0∞) :
    (∑' x, f x * g x) ≤ halfPow (∑' x, f x ^ 2) * halfPow (∑' x, g x ^ 2) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq s f g Real.HolderConjugate.two_two
  simp only [ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num))
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)))

private noncomputable abbrev hsNorm {X : Type*} (K : X → X → ℝ≥0∞) :=
  halfPow (∑' x, ∑' y, K x y ^ 2)

private theorem hs_composition {X : Type*} (K J : X → X → ℝ≥0∞) :
    hsNorm (fun x z => ∑' y, K x y * J y z) ≤ hsNorm K * hsNorm J := by
  unfold hsNorm halfPow
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  calc
    _ ≤ ∑' x, ∑' z, (∑' y, K x y ^ 2) * (∑' y, J y z ^ 2) := by
      refine tsum_le_tsum fun x => tsum_le_tsum fun z => ?_
      exact (pow_le_pow_left' (schwarz (K x) (fun y => J y z)) 2).trans_eq (by rw [mul_pow, halfSq, halfSq])
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, tsum_comm (f := fun z y => J y z ^ 2), ENNReal.tsum_mul_right]

private theorem word_snoc {X : Type*} {n : ℕ} (K : Fin (n+2) → X → X → ℝ≥0∞)
    (A : Fin (n+1) → X) (x : X) :
    (∏ j, K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      (∏ j : Fin n, K j.castSucc.castSucc (A j.castSucc) (A j.succ)) *
        K (Fin.last n).castSucc (A (Fin.last n)) x * K (Fin.last (n+1)) x (A 0) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Auxiliary170.cast_next, Fin.snoc_castSucc, Fin.snoc_last, Fin.last_add_one, Fin.succ_last,
    ← Fin.castSucc_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc]

private theorem cycle_hs {X : Type*} (n : ℕ) (K : Fin (n+2) → X → X → ℝ≥0∞) :
    (∑' A : Fin (n+2) → X, ∏ j, K j (A j) (A (j+1))) ≤ ∏ j, hsNorm (K j) := by
  induction n with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 2 => X)).tsum_eq, tsum_prod', Fin.prod_univ_two]
    simp_rw [Fin.snocEquiv_apply, word_snoc, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    let e := Equiv.funUnique (Fin 1) X
    simp_rw [← e.symm.tsum_eq]
    change (∑' x, ∑' y, K 0 y x * K 1 x y) ≤ _
    have h := schwarz (fun p : X × X => K 0 p.2 p.1) (fun p => K 1 p.1 p.2)
    simpa only [tsum_prod', tsum_comm (f := fun x y => K 0 y x ^ 2), hsNorm] using h
  | succ n ih =>
    let p := Fin.last (n+1)
    let q := Fin.last (n+2)
    let J := Fin.snoc (α := fun _ => X → X → ℝ≥0∞) (fun i : Fin (n+1) => K i.castSucc.castSucc)
      (fun x z => ∑' y, K p.castSucc x y * K q y z)
    have hEq : (∑' A : Fin (n+3) → X, ∏ j, K j (A j) (A (j+1))) = ∑' A : Fin (n+2) → X, ∏ j, J j (A j) (A (j+1)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (n+3) => X)).tsum_eq, tsum_prod', tsum_comm]
      refine tsum_congr fun A => ?_
      simp only [Fin.snocEquiv_apply, word_snoc, mul_assoc, ENNReal.tsum_mul_left]
      rw [Fin.prod_univ_castSucc (f := fun j => J j (A j) (A (j+1)))]
      simp only [J, Fin.snoc_castSucc, Fin.snoc_last, Auxiliary170.cast_next, Fin.last_add_one, p, q]
    rw [hEq]
    refine (ih J).trans ?_
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun j => hsNorm (K j)),
      Fin.prod_univ_castSucc (f := fun j => hsNorm (K j.castSucc)), mul_assoc]
    simp only [J, Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_le_mul_right (hs_composition (K p.castSucc) (K q)) _

end Z6.Auxiliary2720
end
