module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.PhiBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint.Translation

/-! # Supporting estimates for a clock test on the middle cluster -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary738

noncomputable section

def contactTest (n z : ℝ) (_E : Set Site) (b : Set Bond) (x y : Site) : ℝ≥0 :=
  (clockTest n z (pivotalDist (fun e => decide (e ∈ b)) x y)).toNNReal

theorem measurable_contactTest (n z : ℝ) :
    Measurable (fun s : Set Site × Set Bond × Site × Site =>
      contactTest n z s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  suffices Measurable (fun s : Set Bond × Site × Site =>
      contactTest n z ∅ s.1 s.2.1 s.2.2) from this.comp measurable_snd
  apply measurable_from_prod_countable_left
  rintro ⟨x, y⟩
  have h : Measurable (fun b : Set Bond => fun e => decide (e ∈ b)) :=
    Measurable.of_eval fun e =>
      (measurable_of_countable (fun p : Prop => decide p)).comp (measurable_set_mem e)
  exact (measurable_of_countable (fun m => (clockTest n z m).toNNReal)).comp
    ((Auxiliary107.pivotalDist_measurable x y).comp h)

theorem test_bounds {n z : ℝ} (hz : 0 < z) (hn : z ≤ n) (m : ℕ) :
    0 ≤ clockTest n z m ∧ clockTest n z m ≤ 1 := by
  have hn' := hz.trans_le hn
  have ha : 0 ≤ 1 - z / n := sub_nonneg.mpr ((div_le_one hn').mpr hn)
  exact ⟨pow_nonneg ha _, pow_le_one₀ ha (sub_le_self _ (by positivity))⟩

theorem test_le {n z : ℝ} (hz : 0 < z) (hn : z ≤ n) :
    ∀ E b x y, contactTest n z E b x y ≤ 1 := by
  intro E b x y
  exact Real.toNNReal_le_one.mpr (test_bounds hz hn _).2

/-- Every edge on a path from x is internal to the original cluster of x. -/
private theorem retain {ω ρ σ : Bond → Bool} {x y : Site} (hρ : ρ ≤ ω)
    (h : ∀ e, ρ e = true → (∀ v ∈ e.1, v ∈ cluster ω x) → σ e = true)
    (hy : y ∈ cluster ρ x) : y ∈ cluster σ x := by
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b ha hab ih =>
    obtain ⟨hne, he⟩ := hab
    refine ih.tail ⟨hne, h _ he ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact cluster_mono hρ x ha
    · exact cluster_mono hρ x (ha.tail ⟨hne, he⟩)

private theorem internal_dist {ω : Bond → Bool} {E : Set Site} (hE : E ∈ clusters ω)
    {x : Site} (hx : x ∈ E) (y : Site) :
    pivotalDist (fun e => @decide (e ∈ {e : Bond | ω e = true ∧ ∀ v ∈ e.1, v ∈ E}) (propDecidable _)) x y =
      pivotalDist ω x y := by
  have heq : cluster ω x = E := by
    obtain ⟨u, rfl⟩ := hE
    exact cluster_eq_of_mem hx
  let σ : Bond → Bool := fun e => decide (ω e = true ∧ ∀ v ∈ e.1, v ∈ E)
  have hσω : σ ≤ ω := fun e => Bool.le_iff_imp.mpr fun h => (of_decide_eq_true h).1
  have hr : y ∈ cluster ω x → y ∈ cluster σ x :=
    retain le_rfl fun _ h h' => decide_eq_true ⟨h, heq ▸ h'⟩
  have hdec : (fun e => @decide (e ∈ {e : Bond | ω e = true ∧ ∀ v ∈ e.1, v ∈ E})
      (propDecidable _)) = σ := by
    funext e
    unfold σ
    exact congrArg (@decide _) (Subsingleton.elim _ _)
  rw [hdec]
  suffices pivotalBonds σ x y = pivotalBonds ω x y from congrArg Set.ncard this
  apply Set.Subset.antisymm
  · rintro e ⟨ho, hc, hd⟩
    refine ⟨Bool.le_iff_imp.mp (hσω e) ho, cluster_mono hσω _ hc, fun hy => hd ?_⟩
    refine retain (ω := ω) (ρ := Function.update ω e false) ?_ ?_ hy
    · intro b
      by_cases hb : b = e
      · simp [hb]
      · simp [hb]
    · intro b hb hi
      by_cases hbe : b = e
      · simp [hbe] at hb
      rw [Function.update_of_ne hbe] at hb ⊢
      exact decide_eq_true ⟨hb, heq ▸ hi⟩
  · exact fun _ h => pivotalBonds_antitone hσω (hr h.2.1) h

@[expose] def internalTest (n z : ℝ) (ω : Bond → Bool) (E : Set Site) (x y : Site) : ℝ≥0 :=
  contactTest n z E {e : Bond | ω e = true ∧ ∀ v ∈ e.1, v ∈ E} x y

theorem internal_eq {n z : ℝ} (hz : 0 < z) (hn : z ≤ n)
    {ω : Bond → Bool} {E : Set Site} (hE : E ∈ clusters ω) {x : Site} (hx : x ∈ E) (y : Site) :
    (internalTest n z ω E x y : ℝ) = clockTest n z (pivotalDist ω x y) := by
  unfold internalTest contactTest
  rw [Real.coe_toNNReal _ (test_bounds hz hn _).1]
  exact congrArg (clockTest n z) (internal_dist hE hx y)

theorem block_eq (L : ℕ) (β : ℝ≥0) {n z : ℝ} (hz : 0 < z) (hn : z ≤ n) :
    markedBlock L β (fun η E x y => (internalTest n z η E x y : ℂ)) =
    markedBlock L β (fun η _ x y => clockTest n (z : ℂ) (pivotalDist η x y)) := by
  suffices h : markedContactKernel L β (fun η E x y => (internalTest n z η E x y : ℂ)) =
      markedContactKernel L β (fun η _ x y => clockTest n (z : ℂ) (pivotalDist η x y)) by
    unfold markedBlock
    rw [h]
  funext A C
  unfold markedContactKernel
  refine integral_congr_ae (Eventually.of_forall fun ω => tsum_congr fun E =>
    tsum_congr fun x => tsum_congr fun y => ?_)
  congr 1
  have hE : E.val ∈ clusters (closeAt (A ∪ C) ω) := by
    obtain ⟨v, -, hv⟩ := E.property
    exact ⟨v, hv.symm⟩
  have h := congrArg Complex.ofReal (internal_eq hz hn hE x.property y.val)
  simpa [clockTest] using h

theorem exposure_eq (L : ℕ) (β : ℝ≥0) {n z : ℝ} (hz : 0 < z) (hn : z ≤ n)
    (θ : UnitAddTorus (Fin 6)) (part : ℂ → ℝ) :
    let graph := ContactGraph.path 2 false
    let a : Fin 3 → ℕ := ![1, 0, 1]
    let phase := fun (v : (i : Fin 3) → Fin (a i) → Site) =>
      mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ
    exposureG L β graph (0 : Fin 3) a (fun η A ℓ v =>
      (internalTest n z (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2
        (ℓ (1 : Fin 2)).1 : ℝ≥0∞) * ENNReal.ofReal (part (phase v))) =
    exposureG L β graph (0 : Fin 3) a (fun η _ ℓ v =>
      ENNReal.ofReal (clockTest n z (pivotalDist (η (1 : Fin 3))
        (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1)) * ENNReal.ofReal (part (phase v))) := by
  intro graph a phase
  unfold exposureG exposureSum
  congr 2
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  split
  · rename_i h
    congr 1
    unfold labelledWeight
    refine tsum_congr fun ℓ => tsum_congr fun v => ?_
    by_cases hx : (ℓ (0 : Fin 2)).2 ∈ A (1 : Fin 3)
    · dsimp only
      congr 2
      rw [← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal (internal_eq hz hn (h.1.1 (1 : Fin 3)) hx _)
    · have hw : (∏ e, if (ℓ e).1 ∈ A (graph.ends e).1 ∧ (ℓ e).2 ∈ A (graph.ends e).2 then
          ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
        split
        · rename_i he
          exact (hx he.2).elim
        · rfl
      rw [hw, zero_mul, zero_mul, zero_mul]
  · rfl

variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}

private theorem block_norm (f : ContactMultiplier) (A : Set Site) :
    markedBlock L β f (normalizedMark L β θ) A =
      markedBlock L β f (fourierMark θ) A / (Real.sqrt (phi L β θ) : ℂ) := by
  by_cases ha : A.Finite
  · obtain ⟨a, rfl⟩ := ha.exists_finset_coe
    rw [markedBlock, markedBlock, finLift_coe, finLift_coe, volumeBiasedComplex,
      volumeBiasedComplex, div_right_comm]
    apply congrArg (· / (chiReal L β : ℂ))
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_div_assoc]
    congr 1
    by_cases hc : (cluster ω 0).Finite
    · obtain ⟨c, hc⟩ := hc.exists_finset_coe
      rw [← hc, finLift_coe, finLift_coe, div_right_comm]
      congr 1
      rw [← tsum_div_const]
      refine tsum_congr fun z => ?_
      rw [normalizedMark, mul_div_assoc]
    · simp [finLift, hc]
  · simp [markedBlock, finLift, ha]

theorem normalize (f : ContactMultiplier) (hp : 0 < phi L β θ)
    (hi : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (fourierMark θ (cluster ω 0)) *
      markedBlock L β f (fourierMark θ) (cluster ω 0)) (percolationMeasure L β)) :
    let u := normalizedMark L β θ
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (u (cluster ω 0)) * markedBlock L β f u (cluster ω 0)) (percolationMeasure L β) ∧
    clusterInner L β u (markedBlock L β f u) =
      clusterInner L β (fourierMark θ) (markedBlock L β f (fourierMark θ)) / (phi L β θ : ℂ) := by
  intro u
  have he (ω : Bond → Bool) :
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        conj (u (cluster ω 0)) * markedBlock L β f u (cluster ω 0) =
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * conj (fourierMark θ (cluster ω 0)) *
        markedBlock L β f (fourierMark θ) (cluster ω 0) / (phi L β θ : ℂ) := by
    unfold u
    rw [block_norm, normalizedMark, map_div₀, Complex.conj_ofReal, ← mul_div_assoc _ (conj _) _,
      div_mul_div_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hp.le]
  refine ⟨(hi.div_const _).congr (Eventually.of_forall fun ω => (he ω).symm), ?_⟩
  unfold clusterInner volumeBiasedComplex
  simp_rw [← mul_assoc, he]
  rw [integral_div, div_right_comm]

theorem frequency (θ : UnitAddTorus (Fin 6)) :
    ∃ k : EuclideanSpace ℝ (Fin 6), ‖k‖ = torusFreqNorm θ ∧
      ∀ x : Site, F16.latticePhase k x = mFourier x θ := by
  have repr (t : UnitAddCircle) : ∃ x : ℝ, (x : UnitAddCircle) = t ∧ |x| = ‖t‖ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨x - round x, ?_, UnitAddCircle.norm_eq.symm⟩
    have hz : ((round x : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨round x, by simp⟩
    rw [AddCircle.coe_sub, hz, sub_zero]
  choose r hr hr' using fun i => repr (θ i)
  let k : EuclideanSpace ℝ (Fin 6) := (2 * Real.pi) • WithLp.toLp 2 r
  refine ⟨k, ?_, fun x => ?_⟩
  · simp only [k, norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi by positivity),
      PiLp.norm_eq_of_L2, Real.norm_eq_abs, hr', torusFreqNorm]
  · have ht : θ = fun i => ((r i : ℝ) : UnitAddCircle) := funext fun i => (hr i).symm
    rw [ht, F16.latticePhase, mul_comm, real_inner_comm]
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum]
    congr 1
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, k, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem psi_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    F22.psiAtFrequency L β θ = 1 / (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12) := by
  unfold F22.psiAtFrequency profilePsi
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

/-- Identify the derivative with the joining-pair transform to use the quantitative
attachment estimate even when the absolute derivative exponent is very small. -/
theorem deriv_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : 0 < (β : ℝ)) (θ : UnitAddTorus (Fin 6))
    (hd : DifferentiableAt ℝ (fun t : ℝ => chiReal L t * phi L t.toNNReal θ) (β : ℝ))
    (hs : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ)) :
    deriv (fun t : ℝ => chiReal L t * phi L t.toNNReal θ) (β : ℝ) /
      (flowG L β * chiReal L β ^ 2) = (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re := by
  have hg : ∀ z : Site, ‖(mFourier z θ).re‖ ≤ 1 := fun z => Auxiliary23.abs_re_mFourier_le θ z
  have h := (Auxiliary825.hasDerivWithinAt_marked hL hβ hg).hasDerivAt (Ici_mem_nhds hb)
  have he : (fun t : ℝ => chiReal L t * phi L t.toNNReal θ) =ᶠ[𝓝 (β : ℝ)]
      fun t => ∑' z, (twoPoint L t.toNNReal z).toReal * (mFourier z θ).re := by
    have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    filter_upwards [Ioi_mem_nhds hb,
      (isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds hsub] with t ht ht'
    rw [Auxiliary23.phi_eq_tsum (show (t.toNNReal : ℝ≥0∞) < criticalIntensity L from ht'),
      Real.coe_toNNReal _ ht.le, mul_div_cancel₀ _ (chiReal_pos ht').ne']
  rw [hd.hasDerivAt.unique (h.congr_of_eventuallyEq he), Complex.re_tsum hs, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, sigmaLaw, Auxiliary825.pointDeriv_eq, div_mul_eq_mul_div]

theorem term_eq {k : EuclideanSpace ℝ (Fin 6)}
    (hk : ∀ x : Site, F16.latticePhase k x = mFourier x θ)
    (L : ℕ) (β : ℝ≥0) (n z : ℝ) :
    (∑' x, F16.latticePhase k x * ((∫ ω, if x ∈ cluster ω 0 then
        clockTest n z (pivotalDist ω 0 x) else 0 ∂percolationMeasure L β : ℝ) : ℂ)) =
    ∑' x, ((∫ ω in {ω | x ∈ cluster ω 0}, clockTest n z (pivotalDist ω 0 x)
        ∂percolationMeasure L β : ℝ) : ℂ) * mFourier x θ := by
  refine tsum_congr fun x => ?_
  rw [hk, mul_comm, ← integral_indicator (measurableSet_mem_cluster x)]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

private theorem scalar_errors {p q D E : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1)
    (he : |p⁻¹ - q⁻¹| ≤ E) (ha : |D / p ^ 2 - 1| ≤ E) :
    |p - q| ≤ E ∧ |D - q ^ 2| ≤ 3 * E := by
  have h₁ : |p - q| ≤ E := by
    calc
      _ = |(q⁻¹ - p⁻¹) * (p * q)| := by field_simp
      _ ≤ E := by
        rw [abs_mul, abs_of_pos (mul_pos hp hq), abs_sub_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right hp.le hq').trans hp')).trans he
  refine ⟨h₁, ?_⟩
  have h₂ : |D - p ^ 2| ≤ E := by
    have h : |D / p ^ 2 - 1| * p ^ 2 ≤ E :=
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hp.le hp')).trans ha
    rwa [← abs_of_nonneg (sq_nonneg p), ← abs_mul, sub_mul,
      abs_of_nonneg (sq_nonneg p), div_mul_cancel₀ _ (by positivity), one_mul] at h
  have h₃ : |p ^ 2 - q ^ 2| ≤ E * 2 := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hp hq)]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by norm_num) |>.trans_eq (mul_comm _ _)
  linarith only [abs_sub_le D (p ^ 2) (q ^ 2), h₂, h₃]

private theorem model {r z : ℝ} (hr : 0 ≤ r) (hz : 0 < z) :
    let q := 1 / (1 + r)
    let t := q ^ 2 * clockRadialKernel z q
    0 < q ∧ q ≤ 1 ∧ |t| ≤ 1 ∧ z ^ 2 * (q * t) = z * q ^ 2 - q + 1 / (1 + z + r) := by
  intro q t
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht : t = q ^ 2 * (1 + z * q)⁻¹ := rfl
  refine ⟨hq, hq', ?_, ?_⟩
  · rw [ht, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg q)
      (inv_le_one_of_one_le₀ (by linarith [mul_pos hz hq]))).trans (pow_le_one₀ hq.le hq')
  · rw [ht]
    have h : 1 + z * q = (1 + z + r) / (1 + r) := by unfold q; field_simp; ring
    rw [h]
    unfold q
    field_simp
    ring

private theorem scaled_error {z p q D t E f : ℝ} {X P F : ℂ}
    (hz : 0 < z) (hE : 0 ≤ E)
    (ht : |t| ≤ 1) (hm : z ^ 2 * (q * t) = z * q ^ 2 - q + f)
    (hp : |p - q| ≤ E) (hd : |D - q ^ 2| ≤ 3 * E)
    (hc : ‖X - P‖ ≤ E) (hf : ‖F - (f : ℂ)‖ ≤ E * (1 + z) ^ 2)
    (hi : (z : ℂ) ^ 2 * P = ((z * D - p : ℝ) : ℂ) + F) :
    z ^ 2 * ‖X - ((p * t : ℝ) : ℂ)‖ ≤ 10 * E * max 1 (z ^ 2) := by
  have hm' := congrArg Complex.ofReal hm
  push_cast at hm' hi
  have he : (z : ℂ) ^ 2 * (X - ((p * t : ℝ) : ℂ)) =
      (z : ℂ) ^ 2 * (X - P) + (F - f) +
        ((z * (D - q ^ 2) - (p - q) - z ^ 2 * (p - q) * t : ℝ) : ℂ) := by
    push_cast
    linear_combination hi - hm'
  have ha : |z * (D - q ^ 2) - (p - q) - z ^ 2 * (p - q) * t| ≤
      z * (3 * E) + E + z ^ 2 * E := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ hp)) ?_)
    · rw [abs_mul, abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left hd hz.le
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z)]
      exact (mul_le_of_le_one_right (by positivity) ht).trans
        (mul_le_mul_of_nonneg_left hp (sq_nonneg z))
  have hsq : ‖(z : ℂ) ^ 2‖ = z ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.le]
  rw [← hsq, ← norm_mul, he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, hsq, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg z)) hf) ha).trans ?_
  have hm₁ : 1 ≤ max 1 (z ^ 2) := le_max_left _ _
  have hm₂ : z ^ 2 ≤ max 1 (z ^ 2) := le_max_right _ _
  have hm₃ : z ≤ max 1 (z ^ 2) := by nlinarith [sq_nonneg (z - 1)]
  linarith only [mul_le_mul_of_nonneg_left hm₁ hE, mul_le_mul_of_nonneg_left hm₂ hE,
    mul_le_mul_of_nonneg_left hm₃ hE]

/-- Before dividing by the Fourier normalization we keep four millionths in the
exponent. The frequency radius costs two millionths in the reciprocal bound. -/
theorem estimates {d w z p D A B C e : ℝ} {X P F : ℂ}
    (hd : 0 < d) (hd' : d ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ d ^ (-(1 / 1000000 : ℝ)))
    (hz : 0 < z) (hp : 0 < p) (hp' : p ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (he : 4 / 1000000 < e)
    (ha : |p⁻¹ - 1 - w ^ 2 / 12| + |D / p ^ 2 - 1| ≤ A * d ^ (2 / 100000 : ℝ))
    (hf : ‖F - (1 / (1 + z + w ^ 2 / 12) : ℝ)‖ ≤ B * d ^ e * (1 + z) ^ 2)
    (hc : ‖X - P‖ ≤ C * d ^ (3 / 5 : ℝ))
    (hi : (z : ℂ) ^ 2 * P = ((z * D - p : ℝ) : ℂ) + F) :
    let q := 1 / (1 + w ^ 2 / 12)
    let t := q ^ 2 * clockRadialKernel z q
    let H := 10 * (A + B + C) * (A + 2) * d ^ (2 / 1000000 : ℝ)
    (z ∈ Set.Ioc 0 (1 / 2) → ‖X / (p : ℂ) - (t : ℂ)‖ ≤ H / z ^ 2) ∧
    (z ∈ Set.Icc 1 (d ^ (-(1 / 10 : ℝ))) → ‖X / (p : ℂ) - (t : ℂ)‖ ≤ H) := by
  intro q t H
  let E := (A + B + C) * d ^ (4 / 1000000 : ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hb {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ A + B + C) (hb : 4 / 1000000 ≤ b) :
      a * d ^ b ≤ E :=
    mul_le_mul ha₁ (Real.rpow_le_rpow_of_exponent_ge hd hd' hb) (by positivity) (by positivity)
  have hae := ha.trans (hb hA.le (by linarith) (by norm_num))
  obtain ⟨hq, hq', ht, hm⟩ := model (show 0 ≤ w ^ 2 / 12 by positivity) hz
  have hiq : |p⁻¹ - q⁻¹| ≤ E := by
    unfold q
    rw [one_div, inv_inv, ← sub_sub]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hae
  obtain ⟨hpp, hD⟩ := scalar_errors hp hp' hq hq' hiq
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hae)
  have hs := scaled_error hz hE ht hm hpp hD
    (hc.trans (hb hC.le (by linarith) (by norm_num)))
    (hf.trans (mul_le_mul_of_nonneg_right (hb hB.le (by linarith) he.le) (sq_nonneg _))) hi
  have hpinv : p⁻¹ ≤ (A + 2) * d ^ (-(2 / 1000000 : ℝ)) := by
    have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd'
      (show -(2 / 1000000 : ℝ) ≤ 0 by norm_num)
    have h₂ : w ^ 2 ≤ d ^ (-(2 / 1000000 : ℝ)) := by
      refine (pow_le_pow_left₀ hw hw' 2).trans_eq ?_
      rw [← Real.rpow_mul_natCast hd.le]
      norm_num
    have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd'
      (show -(2 / 1000000 : ℝ) ≤ 2 / 100000 by norm_num)) hA.le
    linarith only [h₁, h₂, h₃, (le_abs_self _).trans ((le_add_of_nonneg_right
      (abs_nonneg _)).trans ha)]
  have hfinal : z ^ 2 * ‖X / (p : ℂ) - (t : ℂ)‖ ≤ H * max 1 (z ^ 2) := by
    have hdiv : X / (p : ℂ) - (t : ℂ) = (X - ((p * t : ℝ) : ℂ)) / p := by
      rw [Complex.ofReal_mul p t, sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_eq_mul_inv, ← mul_assoc]
    refine (mul_le_mul hs hpinv (inv_nonneg.mpr hp.le) (by positivity)).trans_eq ?_
    have hr : d ^ (4 / 1000000 : ℝ) * d ^ (-(2 / 1000000 : ℝ)) = d ^ (2 / 1000000 : ℝ) := by
      rw [← Real.rpow_add hd]
      norm_num
    unfold E H
    rw [← hr]
    ring
  constructor
  · intro h
    rw [max_eq_left (by nlinarith [h.2] : z ^ 2 ≤ 1), mul_one, mul_comm] at hfinal
    exact (le_div_iff₀ (by positivity)).mpr hfinal
  · intro h
    rw [max_eq_right (by nlinarith [h.1] : 1 ≤ z ^ 2), mul_comm H] at hfinal
    exact le_of_mul_le_mul_left hfinal (by positivity)

end
end Auxiliary738
end Z6
