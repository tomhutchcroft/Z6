module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.CovarianceSign
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.ContinuumIntegrals

/-!
# Holomorphic cycle transforms on the filter disk

We represent the weighted readings by a finite measure. Cauchy's estimate on an intermediate disk
then gives a common integrable derivative bound.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2986.ClockCycleErrorsHolomorphicOnFilterDisk
noncomputable section

abbrev disk := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
abbrev big := Metric.ball (1 / 4 : ℂ) (1 / 4)
abbrev mid := Metric.ball (1 / 4 : ℂ) (3 / 16)

abbrev Controlled (B : ℝ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f disk ∧ ∀ z ∈ disk, ‖f z‖ ≤ B

theorem Controlled.sub {A B C : ℝ} {f g : ℂ → ℂ} (hf : Controlled A f)
    (hg : Controlled B g) (h : A + B ≤ C) : Controlled C (fun z => f z - g z) :=
  ⟨hf.1.sub hg.1, fun z hz =>
    (norm_sub_le _ _).trans ((add_le_add (hf.2 z hz) (hg.2 z hz)).trans h)⟩

theorem polynomials {C : ℝ} (j : ℕ) (E : Fin j → ℂ → ℂ) (P : Fin j → Polynomial ℂ)
    (B : ℝ) (hE : ∀ i, Controlled C (E i))
    (hP : ∀ i z, z ∈ disk → ‖(P i).eval z‖ ≤ B) :
    Controlled (j * B * C) (fun z => ∑ i, (P i).eval z * E i z) := by
  constructor
  · let f (i : Fin j) (z : ℂ) := (P i).eval z * E i z
    have h : AnalyticOnNhd ℂ (∑ i, f i) disk := by
      refine Finset.analyticOnNhd_sum _ fun i _ z hz => ?_
      exact (((P i).differentiable.differentiableOn.analyticOnNhd isOpen_univ) z
        (mem_univ z)).mul ((hE i).1 z hz)
    rw [show (fun z => ∑ i, (P i).eval z * E i z) = ∑ i, f i by
      ext z : 1
      simp only [Finset.sum_apply, f]]
    exact h
  · intro z hz
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin j, B * C := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (hP i z hz) ((hE i).2 z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (hP i z hz))
      _ = _ := by simp [mul_assoc]

-- Cauchy's estimate on the intermediate disk gives one integrable derivative bound.
private theorem integrate {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : ℂ → X → ℂ) {B : X → ℝ} (hB : Integrable B μ)
    (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ x z, z ∈ big → DifferentiableAt ℂ (fun u => F u x) z)
    (hn : ∀ x z, z ∈ big → ‖F z x‖ ≤ B x) :
    (∀ z ∈ disk, Integrable (F z) μ) ∧
    Controlled (∫ x, B x ∂μ) (fun z => ∫ x, F z x ∂μ) := by
  have h₁ : disk ⊆ mid := Metric.closedBall_subset_ball (by norm_num)
  have h₂ : mid ⊆ big := Metric.ball_subset_ball (by norm_num)
  have hi (z) (hz : z ∈ mid) : Integrable (F z) μ :=
    hB.mono' (hm z) (Eventually.of_forall fun x => hn x z (h₂ hz))
  refine ⟨fun z hz => hi z (h₁ hz), ?_, fun z hz =>
    norm_integral_le_of_norm_le hB (Eventually.of_forall fun x => hn x z (h₂ (h₁ hz)))⟩
  suffices h : DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) mid from
    (h.analyticOnNhd Metric.isOpen_ball).mono h₁
  intro z hz
  let G := fun u x => deriv (fun y => F y x) u
  have hG : AEStronglyMeasurable (G z) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun y x => (y - z)⁻¹ * (F y x - F z x))
      (fun y => ((hm y).sub (hm z)).const_mul _) (Eventually.of_forall fun x => ?_)
    apply (hd x z (h₂ hz)).hasDerivAt.tendsto_slope.congr'
    exact Eventually.of_forall fun y => by simp only [slope_def_field, div_eq_inv_mul]
  have hb (x) (u) (hu : u ∈ mid) : ‖G u x‖ ≤ B x / (1/16) := by
    have hs : Metric.closedBall u (1/16) ⊆ big := by
      intro v hv
      rw [Metric.mem_closedBall] at hv
      rw [Metric.mem_ball] at hu ⊢
      linarith [dist_triangle v u (1/4 : ℂ)]
    have H : DifferentiableOn ℂ (fun y => F y x) big :=
      fun y hy => (hd x y hy).differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (H.diffContOnCl_ball hs) fun y hy => hn x y (hs (Metric.sphere_subset_closedBall hy))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.isOpen_ball.mem_nhds hz) (Eventually.of_forall hm) (hi z hz) hG
    (Eventually.of_forall hb) (hB.div_const _) (Eventually.of_forall fun x u hu =>
      (hd x u (h₂ hu)).hasDerivAt)).2.differentiableAt.differentiableWithinAt

private theorem quarter {z : ℂ} (hz : z ∈ big) : 0 ≤ z.re := by
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  have h := (Complex.re_le_norm _).trans hz.le
  norm_num at h
  linarith

private theorem geom {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z - 1/4‖ ≤ 1/4) (N : ℕ) : ‖clockTest n z N‖ ≤ 1 := by
  have hp : 0 < n := zero_lt_one.trans_le hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  change ‖(1 - z / (n : ℂ)) ^ N‖ ≤ 1
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [show 1 - z / (n : ℂ) = ((n : ℂ) - z)/n by rw [sub_div, div_self hn'], norm_div,
    Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_one hp]
  have eq : ‖(n : ℂ) - 1 / 4‖ = n - 1/4 := by
    rw [show (n : ℂ) - 1/4 = ((n - 1/4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  exact (norm_sub_le_norm_sub_add_norm_sub (n : ℂ) (1/4) z).trans
    (by rw [eq, norm_sub_rev (1/4 : ℂ) z]; linarith)

private theorem radial {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : 0 ≤ z.re) :
    1 + z * (r : ℂ) ≠ 0 ∧ ‖clockRadialKernel z r‖ ≤ 1 := by
  have h : 1 ≤ ‖1 + z * (r : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [mul_nonneg hz hr]
  refine ⟨norm_pos_iff.mp (zero_lt_one.trans_le h), ?_⟩
  change ‖(1 + z * (r : ℂ))⁻¹‖ ≤ 1
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

abbrev Space := EuclideanSpace ℝ (Fin 6)

theorem psi (w : Space) : 0 ≤ profilePsi w ∧ profilePsi w ≤ 1 := by
  unfold profilePsi
  have h : 1 ≤ 1 + ‖w‖ ^ 2 / 12 := le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

theorem mark (w : Space) (i : Fin 3) :
    0 ≤ clockMarkWeight i (profilePsi w) ∧ clockMarkWeight i (profilePsi w) ≤ 3 := by
  obtain ⟨hr,hr'⟩ := psi w
  fin_cases i
  · norm_num [clockMarkWeight]
  · exact ⟨hr, hr'.trans (by norm_num)⟩
  · change 0 ≤ profilePsi w + 2 * profilePsi w ^ 2 ∧
      profilePsi w + 2 * profilePsi w ^ 2 ≤ 3
    exact ⟨by positivity, by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]⟩

theorem density_bound (R : ℕ) :
    ∃ B > (0 : ℝ), ∀ m : ℕ, 4 ≤ m → m ≤ R → ∀ a : Fin m → Fin 3,
      (∫ w, profilePsi w ^ m * ∏ i, clockMarkWeight (a i) (profilePsi w) ∂omegaMeasure) ≤ B := by
  let g (w : Space) := profilePsi w ^ 4 * (3 : ℝ) ^ R
  have h : Integrable g omegaMeasure := by
    apply Integrable.mul_const
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    simpa only [Real.rpow_natCast] using (continuum_integrals.1 (4 : ℕ) (by norm_num)).1
  refine ⟨1 + |∫ w, g w ∂omegaMeasure|, by positivity, fun m hm hR a => ?_⟩
  refine le_trans (b := ∫ w, g w ∂omegaMeasure) ?_ (by linarith [le_abs_self (∫ w, g w ∂omegaMeasure)])
  apply integral_mono_of_nonneg _ h
  · refine Eventually.of_forall fun w => ?_
    have hp := psi w
    have hprod : ∏ i, clockMarkWeight (a i) (profilePsi w) ≤ (3 : ℝ) ^ R := by
      calc
        _ ≤ ∏ _ : Fin m, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => (mark w (a i)).1) (fun i _ => (mark w (a i)).2)
        _ ≤ _ := by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hR)
    exact mul_le_mul (pow_le_pow_of_le_one hp.1 hp.2 hm) hprod
      (Finset.prod_nonneg fun i _ => (mark w (a i)).1) (pow_nonneg hp.1 _)
  · exact Eventually.of_forall fun w =>
      mul_nonneg (pow_nonneg (psi w).1 _) (Finset.prod_nonneg fun i _ => (mark w (a i)).1)

theorem diagonal_nonneg (L : ℕ) (β : ℝ≥0) (u : Set Site → ℂ) (f : Set Site → ℝ)
    (hf : ∀ A, 0 ≤ f A) :
    0 ≤ (clusterInner L β u (fun A => (f A : ℂ) * u A)).re := by
  let g (ω : Bond → Bool) : ℝ :=
    ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0) * ‖u (cluster ω 0)‖ ^ 2
  have h (ω : Bond → Bool) :
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (u (cluster ω 0)) * ((f (cluster ω 0) : ℂ) * u (cluster ω 0))) = (g ω : ℂ) := by
    unfold g
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
        ← Complex.mul_conj', mul_assoc]
    ring
  unfold clusterInner volumeBiasedComplex
  simp_rw [h]
  rw [integral_complex_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_nonneg (integral_nonneg fun ω => mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (hf _)) (sq_nonneg _)) ENNReal.toReal_nonneg

variable {d : ℕ}

private theorem parameter (v : Bool) {x : ℝ} (hx : x ∈ Icc 0 (1/2)) {z : ℂ} (hz : z ∈ big) :
    let t (u : ℂ) := if v then u else (x : ℂ)
    DifferentiableAt ℂ t z ∧ 0 ≤ (t z).re ∧ ‖t z - 1/4‖ ≤ 1/4 := by
  cases v
  · refine ⟨differentiableAt_const _, hx.1, ?_⟩
    change ‖(x : ℂ) - 1/4‖ ≤ 1/4
    rw [show (x : ℂ) - 1/4 = ((x - 1/4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact ⟨differentiableAt_id, quarter hz, by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact hz.le⟩

theorem model (m : Measure Space) (ρ : Space → ℝ) (hp : ∀ w, 0 ≤ ρ w)
    (hi : Integrable ρ m) (vary : Fin d → Bool) (fixed : Fin d → ℝ)
    (hf : ∀ i, fixed i ∈ Icc 0 (1/2)) :
    let t (z : ℂ) (i : Fin d) := if vary i then z else (fixed i : ℂ)
    let F (z : ℂ) (w : Space) :=
      (ρ w : ℂ) * ∏ i, clockRadialKernel (t z i) (profilePsi w)
    (∀ z ∈ disk, Integrable (F z) m) ∧
      Controlled (∫ w, ρ w ∂m) (fun z => ∫ w, F z w ∂m) := by
  intro t F
  apply integrate F hi
  · intro z
    apply (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
    apply Measurable.aestronglyMeasurable
    change Measurable fun w => ∏ i, (1 + t z i * (profilePsi w : ℂ))⁻¹
    unfold profilePsi
    fun_prop
  · intro w z hz
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_finsetProd
    intro i _
    have h := parameter (vary i) (hf i) hz
    exact (differentiableAt_const _ |>.add (h.1.mul_const _)).inv
      (radial (psi w).1 h.2.1).1
  · intro w z hz
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp w), norm_prod]
    exact mul_le_of_le_one_right (hp w) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (radial (psi w).1 (parameter (vary i) (hf i) hz).2.1).2))

-- The sum and event lemmas are from Z6.Proofs.DecoratedCycleGeometricClockTransferAux.
private theorem sum_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ι κ ρ : Type} [Countable ι] [Countable κ] [Countable ρ]
    (P : Measure Ω) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (Y : ι → κ → ρ → Ω → X) (hY : ∀ i j k, Measurable (Y i j k))
    (w : ι → κ → ρ → ℝ≥0∞) (c : ι → ℝ≥0∞) :
    ∃ μ : Measure X, ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μ = ∫⁻ ω, ∑' i, if ω ∈ E i then
        (∑' j, ∑' k, w i j k * f (Y i j k ω)) / c i else 0 ∂P := by
  refine ⟨Measure.sum (fun i => (c i)⁻¹ • Measure.sum (fun j => Measure.sum (fun k =>
    w i j k • (P.restrict (E i)).map (Y i j k)))), fun f hf => ?_⟩
  have hm (i j k) : Measurable fun ω => w i j k * f (Y i j k ω) :=
    measurable_const.mul (hf.comp (hY i j k))
  have hj (i j) : Measurable fun ω => ∑' k, w i j k * f (Y i j k ω) :=
    Measurable.tsum (hm i j)
  have hm' (i) : Measurable fun ω => ∑' j, ∑' k, w i j k * f (Y i j k ω) :=
    Measurable.tsum (hj i)
  rw [lintegral_sum_measure, lintegral_tsum]
  · refine tsum_congr fun i => ?_
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    trans ∫⁻ ω in E i, (∑' j, ∑' k, w i j k * f (Y i j k ω)) / c i ∂P
    · simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ (hm' i), lintegral_sum_measure, lintegral_tsum
        (fun j => (hj i j).aemeasurable)]
      congr 1
      refine tsum_congr fun j => ?_
      rw [lintegral_sum_measure, lintegral_tsum (fun k => (hm i j k).aemeasurable)]
      refine tsum_congr fun k => ?_
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (hY i j k),
        lintegral_const_mul _ (show Measurable (fun ω => f (Y i j k ω)) from hf.comp (hY i j k))]
    · rw [← lintegral_indicator (hE i)]
      rfl
  · intro i
    exact (((hm' i).div_const (c i)).indicator (hE i)).aemeasurable

abbrev Sample (g : ContactGraph) := Option (Fin g.n) → Bond → Bool
abbrev Shapes (g : ContactGraph) := Fin g.n → Finset Site
abbrev Contacts (g : ContactGraph) := Fin g.m → Site × Site
abbrev Marks {g : ContactGraph} (a : Fin g.n → ℕ) := (i : Fin g.n) → Fin (a i) → Site

private theorem cluster_event (A : Finset Site) :
    MeasurableSet {ω | (A : Set Site) ∈ clusters ω} := by
  change MeasurableSet {ω | ∃ x, cluster ω x = (A : Set Site)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private theorem genuine_event {g : ContactGraph} (A : Shapes g) :
    MeasurableSet {ω : Sample g | (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧
      Function.Injective A} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter _ (MeasurableSet.const _)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (cluster_event _).preimage (measurable_pi_apply none)

private theorem alternating_event {g : ContactGraph} (A : Shapes g) :
    MeasurableSet {ω : Sample g |
      (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const _).imp
      ((cluster_event _).preimage (measurable_pi_apply (some i)))
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const _).imp
      ((Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i)))

abbrev Values (d : ℕ) := (Fin d → ℕ) × Iic (1 : ℝ≥0)

private theorem signed {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hi : Integrable f μ) :
    let part (p : ℂ → ℝ) := (∫⁻ x, ENNReal.ofReal (p (f x)) ∂μ).toReal
    ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
      Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ) = ∫ x, f x ∂μ := by
  intro part
  have h := integral_re_add_im hi
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.re,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.im, mul_comm _ RCLike.I] at h
  exact h

variable {g : ContactGraph} {a : Fin g.n → ℕ}

abbrev extend (test : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a)
    (F : (Fin g.n → Bond → Bool) → Contacts g → Marks (g := g) a → ℂ) : ℂ :=
  let part (p : ℂ → ℝ) := test (insert (fun η _ ℓ v => ENNReal.ofReal (p (F η ℓ v))))
  ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
    Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)

private theorem represent {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (r : Fin g.n) (a : Fin g.n → ℕ)
    (law : Sample g → Shapes g → Prop)
    (η : Sample g → Shapes g → Fin g.n → Bond → Bool)
    (hlaw : ∀ A, MeasurableSet {ω | law ω A})
    (Y : (Fin g.n → Bond → Bool) → Contacts g → Marks (g := g) a → Values d)
    (hY : ∀ A ℓ v, Measurable fun ω => Y (η ω A) ℓ v)
    (hfin : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤)
    (insert : LabelledTest g a → LabelledTest g a)
    (cap : Shapes g → Marks (g := g) a → ℝ≥0∞)
    (hcap : ∀ A v, cap A v ≤ 1)
    (heq : ∀ F ξ A ℓ v, insert F ξ A ℓ v = cap A v * F ξ A ℓ v) :
    let test (F) := (exposureSum L β g r law η a F).toReal / exposureUnit L β g a
    ∃ μ : Measure (Values d), IsFiniteMeasure μ ∧
      μ.real univ = test (insert (fun _ _ _ _ => 1)) ∧
      μ.real univ ≤ test (fun _ _ _ _ => 1) ∧
      ∀ f : Values d → ℂ, Measurable f → Integrable f μ →
        extend test insert (fun ξ ℓ v => f (Y ξ ℓ v)) = ∫ x, f x ∂μ := by
  intro test
  let P := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  let E : Shapes g → Set (Sample g) := fun A => {ω | law ω A ∧ (0 : Site) ∈ A r}
  have hE (A) : MeasurableSet (E A) := (hlaw A).inter (MeasurableSet.const _)
  obtain ⟨μ, hμ⟩ := sum_law P E hE (fun A ℓ v ω => Y (η ω A) ℓ v) hY
    (fun A ℓ v => (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * cap A v)
    (fun A => ((A r).card : ℝ≥0∞))
  have he (f : Values d → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, f x ∂μ = exposureSum L β g r law η a (insert (fun ξ _ ℓ v => f (Y ξ ℓ v))) := by
    rw [hμ f hf]
    apply lintegral_congr
    intro ω
    apply tsum_congr
    intro A
    by_cases h : law ω A ∧ (0 : Site) ∈ A r <;>
      simp only [E, Set.mem_ofPred_eq, h, ite_false, labelledWeight, heq, mul_assoc]
  have hle := Auxiliary164.exposure_mono L β g r law η a (insert (fun _ _ _ _ => 1))
    (fun _ _ _ _ => 1) (fun ξ A ℓ v => by rw [heq, mul_one]; exact hcap _ _)
  have hm := he (fun _ => 1) measurable_const
  rw [lintegral_one] at hm
  let ν := ENNReal.ofReal (exposureUnit L β g a)⁻¹ • μ
  have hu := Auxiliary164.exposureUnit_nonneg hb g a
  have hν (f : Values d → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂ν).toReal = test (insert (fun ξ _ ℓ v => f (Y ξ ℓ v))) := by
    unfold ν test
    rw [lintegral_smul_measure, smul_eq_mul, he f hf, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hu), div_eq_mul_inv, mul_comm]
  have hmass := hν (fun _ => 1) measurable_const
  rw [lintegral_one] at hmass
  refine ⟨ν, ⟨?_⟩, hmass, hmass.trans_le ?_, ?_⟩
  · unfold ν
    rw [smul_apply, smul_eq_mul, hm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hle.trans_lt hfin)
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne hle) hu
  · intro f hf hi
    have hp (p : ℂ → ℝ) (h : Measurable p) :=
      hν (fun x => ENNReal.ofReal (p (f x))) (h.comp hf).ennreal_ofReal
    have hs := signed hi
    dsimp only at hs
    rw [hp Complex.re Complex.measurable_re, hp (fun u => -u.re) Complex.measurable_re.neg,
      hp Complex.im Complex.measurable_im, hp (fun u => -u.im) Complex.measurable_im.neg] at hs
    exact hs

abbrev Reading (g : ContactGraph) (d : ℕ) :=
  (Fin g.n → Bond → Bool) → Contacts g → Fin d → ℕ

abbrev Transform (N : Reading g d) (n : ℝ)
    (test : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a) :=
  let one : LabelledTest g a := fun _ _ _ _ => 1
  test (insert one) ≤ test one ∧
  ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ), (∀ i, fixed i ∈ Icc 0 (1/2)) →
    let t (z : ℂ) (i : Fin d) := if vary i then z else (fixed i : ℂ)
    let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Contacts g) :=
      ∏ i, clockTest n (t z i) (N η ℓ i)
    ∀ b : Contacts g → Marks (g := g) a → ℝ≥0, (∀ ℓ v, b ℓ v ≤ 1) →
    Controlled (test one) (fun z => extend test insert (fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ))

private theorem transform {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (r : Fin g.n) (a : Fin g.n → ℕ)
    (law : Sample g → Shapes g → Prop)
    (η : Sample g → Shapes g → Fin g.n → Bond → Bool)
    (hlaw : ∀ A, MeasurableSet {ω | law ω A})
    (hη : ∀ A i, Measurable fun ω => η ω A i)
    (N : Reading g d) (hN : ∀ ℓ, Measurable fun ξ => N ξ ℓ)
    {n : ℝ} (hn : 1 ≤ n)
    (hfin : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤)
    (insert : LabelledTest g a → LabelledTest g a)
    (cap : Shapes g → Marks (g := g) a → ℝ≥0∞)
    (hcap : ∀ A v, cap A v ≤ 1)
    (heq : ∀ F ξ A ℓ v, insert F ξ A ℓ v = cap A v * F ξ A ℓ v) :
    Transform N n (fun F => (exposureSum L β g r law η a F).toReal / exposureUnit L β g a)
      insert := by
  let test (F) := (exposureSum L β g r law η a F).toReal / exposureUnit L β g a
  let one : LabelledTest g a := fun _ _ _ _ => 1
  have rep (b : Contacts g → Marks (g := g) a → ℝ≥0) (h : ∀ ℓ v, b ℓ v ≤ 1) :=
    represent hb r a law η hlaw
      (fun ξ ℓ v => (N ξ ℓ, ⟨b ℓ v, h ℓ v⟩))
      (fun A ℓ v => ((hN ℓ).comp (Measurable.of_eval (hη A))).prodMk measurable_const)
      hfin insert cap hcap heq
  constructor
  · obtain ⟨μ, _, h1, h2, _⟩ := rep (fun _ _ => 1) (fun _ _ => le_rfl)
    exact h1.ge.trans h2
  intro vary fixed hf t F b hb'
  obtain ⟨μ, hm, -, hμ, hrep⟩ := rep b hb'
  let G (z : ℂ) (x : Values d) := (x.2.val : ℂ) * ∏ i, clockTest n (t z i) (x.1 i)
  have hmeas (z) : Measurable (G z) := by
    unfold G
    exact (by fun_prop : Measurable fun x : Values d => (x.2.val : ℂ)).mul
      ((measurable_of_countable (fun v : Fin d → ℕ => ∏ i, clockTest n (t z i) (v i))).comp
        measurable_fst)
  have hdiff (x : Values d) (z) (hz : z ∈ big) :
      DifferentiableAt ℂ (fun u => G u x) z := by
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_finsetProd
    intro i _
    exact ((differentiableAt_const _).sub
      ((parameter (vary i) (hf i) hz).1.div_const _)).pow _
  have hnorm (x : Values d) (z) (hz : z ∈ big) : ‖G z x‖ ≤ 1 := by
    unfold G
    rw [norm_mul, norm_prod]
    have h1 : ‖(x.2.val : ℂ)‖ ≤ 1 := by
      simpa using (show (x.2.val : ℝ) ≤ 1 by exact_mod_cast x.2.property)
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun i _ =>
        geom hn (parameter (vary i) (hf i) hz).2.2 _))).trans h1
  have hd := (integrate G (integrable_const (μ := μ) (1 : ℝ))
    (fun z => (hmeas z).aestronglyMeasurable) hdiff hnorm).2
  let H (z : ℂ) := extend test insert (fun ξ ℓ v => (b ℓ v : ℂ) * F z ξ ℓ)
  have he (z) (hz : z ∈ big) : H z = ∫ x, G z x ∂μ :=
    hrep (G z) (hmeas z) ((integrable_const (μ := μ) (1 : ℝ)).mono'
      (hmeas z).aestronglyMeasurable (Eventually.of_forall fun x => hnorm x z hz))
  have sub : disk ⊆ big := Metric.closedBall_subset_ball (by norm_num)
  change Controlled (test one) H
  constructor
  · intro z hz
    exact (hd.1 z hz).congr (EventuallyEq.symm
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds (sub hz)) he))
  · intro z hz
    rw [he z (sub hz)]
    exact (hd.2 z hz).trans (by simpa using hμ)

theorem disk_claim {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (r : Fin g.n) (a : Fin g.n → ℕ)
    (N : Reading g d) (hN : ∀ ℓ, Measurable fun ξ => N ξ ℓ)
    {n : ℝ} (hn : 1 ≤ n)
    (insert : LabelledTest g a → LabelledTest g a)
    (cap : Shapes g → Marks (g := g) a → ℝ≥0∞)
    (hcap : ∀ A v, cap A v ≤ 1)
    (heq : ∀ F ξ A ℓ v, insert F ξ A ℓ v = cap A v * F ξ A ℓ v)
    (m : Measure Space) (ρ : Space → ℝ) (hp : ∀ w, 0 ≤ ρ w)
    (hi : Integrable ρ m) {C : ℝ} :
    let one : LabelledTest g a := fun _ _ _ _ => 1
    let G := exposureG L β g r a
    let A := exposureIe L β g r a
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a one < ⊤ →
    exposureSum L β g r
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) a one < ⊤ →
    G one + A one ≤ C →
    (G (insert one) ≤ G one → G one + (∫ w, ρ w ∂m) ≤ C) →
    ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ),
      (∀ i, fixed i ∈ Icc 0 (1/2)) →
      let t (z : ℂ) (i : Fin d) := if vary i then z else (fixed i : ℂ)
      let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Contacts g) :=
        ∏ i, clockTest n (t z i) (N η ℓ i)
      let modelF (z : ℂ) (w : Space) :=
        (ρ w : ℂ) * ∏ i, clockRadialKernel (t z i) (profilePsi w)
      (∀ z ∈ disk, Integrable (modelF z) m) ∧
      Controlled C (fun z => extend G insert (fun η ℓ _ => F z η ℓ) -
        (∫ w, modelF z w ∂m)) ∧
      ∀ b : Contacts g → Marks (g := g) a → ℝ≥0, (∀ ℓ v, b ℓ v ≤ 1) →
        let Fb (z : ℂ) := fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ
        Controlled C (fun z => extend G insert (Fb z) - extend A insert (Fb z)) := by
  intro one G A hmG hmA hGA hρ vary fixed hf t F modelF
  have tg : Transform N n G insert :=
    transform hb r a _ (fun ω _ _ => ω none) (genuine_event (g := g))
      (fun _ _ => measurable_pi_apply none) N hN hn hmG insert cap hcap heq
  have ta : Transform N n A insert :=
    transform hb r a _
      (fun ω B i => if g.odd i then closeAt (g.evenNeighbourUnion B i) (ω (some i))
        else ω (some i)) (alternating_event (g := g)) (by
          intro B i
          by_cases h : g.odd i = true
          · simp only [h, ite_true]
            exact (measurable_closeAt _).comp (measurable_pi_apply _)
          · simp only [h]
            exact measurable_pi_apply _) N hN hn hmA insert cap hcap heq
  obtain ⟨hint, hmodel⟩ := model m ρ hp hi vary fixed hf
  refine ⟨hint, ?_, fun b hb' => Controlled.sub (tg.2 vary fixed hf b hb')
    (ta.2 vary fixed hf b hb') hGA⟩
  have h : Controlled (G one) (fun z => extend G insert (fun η ℓ _ => F z η ℓ)) := by
    simpa only [NNReal.coe_one, Complex.ofReal_one, one_mul] using
      tg.2 vary fixed hf (fun _ _ => 1) (fun _ _ => le_rfl)
  exact Controlled.sub h hmodel (hρ tg.1)

/-- The real law at zero bounds both untested masses and the model integral. -/
theorem zero_clock (G A : LabelledTest g a → ℝ)
    (insert : LabelledTest g a → LabelledTest g a)
    (m : Measure Space) (ρ : Space → ℝ) (N : Reading g d) (n e : ℝ)
    (h : ∀ z : Fin d → ℝ, (∀ i, z i ∈ Icc 0 (1/2)) →
      let t (b : Contacts g → Marks (g := g) a → ℝ≥0∞) : LabelledTest g a :=
        fun η _ ℓ v => b ℓ v * ENNReal.ofReal (∏ i, clockTest n (z i) (N η ℓ i))
      let M (w : Space) := ρ w * ∏ i, clockRadialKernel (z i) (profilePsi w)
      Integrable M m ∧ |G (insert (t (fun _ _ => 1))) - (∫ w, M w ∂m)| ≤ e ∧
        ∀ b, (∀ ℓ v, b ℓ v ≤ 1) → |G (insert (t b)) - A (insert (t b))| ≤ e) :
    let one : LabelledTest g a := fun _ _ _ _ => 1
    Integrable ρ m ∧ |G (insert one) - (∫ w, ρ w ∂m)| ≤ e ∧
      |G (insert one) - A (insert one)| ≤ e := by
  obtain ⟨hi, hm, ha⟩ := h (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩)
  simpa [clockRadialKernel, clockTest] using
    And.intro hi (And.intro hm (ha (fun _ _ => 1) (fun _ _ => le_rfl)))

theorem read_measurable (k d : ℕ) (pos : Fin d ↪ Fin (2 * k))
    (ℓ : Fin (2 * k) → Site × Site) :
    Measurable fun (η : Fin (2 * k) → Bond → Bool) (i : Fin d) =>
      pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1 :=
  Measurable.of_eval fun _ => (Auxiliary107.pivotalDist_measurable _ _).comp (measurable_pi_apply _)

theorem cap_diagonal (L : ℕ) (β : ℝ≥0) (u : Set Site → ℂ)
    {r : ℕ} (cap : Finset Site → (Fin r → Site) → ℝ≥0) :
    let f := finLift fun A : Finset Site =>
      (∑ v : Fin r → A, (cap A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ r
    0 ≤ (clusterInner L β u (fun A => (f A : ℂ) * u A)).re := by
  intro f
  apply diagonal_nonneg
  intro A
  unfold f finLift
  split
  · have hz : 0 ≤ zetaReal L β := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (pow_nonneg hz _)
  · exact le_rfl

end
end Auxiliary2986.ClockCycleErrorsHolomorphicOnFilterDisk
end Z6
