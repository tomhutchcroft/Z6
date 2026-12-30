module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec9
import all Z6.Common.VarianceBudgetLsc
import all Z6.Common.ParametricScoreContinuous
import Z6.Common.RootScoreFlux
import Z6.Common.RootScore
import Z6.Common.AttachMomentDerivative
import Z6.Common.FlowRatesContinuous
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Continuity for the subcritical first exit

Truncate the volume-biased variances in both radius and size. Joint continuity in frequency allows
the compact torus supremum.
-/

section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary851

open Common.RootScore Common.ParametricScore

private abbrev Site := Fin 6 → ℤ
private abbrev Freq := UnitAddTorus (Fin 6)
variable {L : ℕ} {b : ℝ≥0}

private theorem makeWindow (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Auxiliary928.Window L b := by
  have hp := rootScore_param_continuousOn_of_inputs
    @rootScoreOff_flux_bound_continuous_integral hL 1 le_rfl hb
  refine ⟨hL, hb, ?_, ?_, ?_, ?_⟩
  · intro F C hF hc
    have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
    simpa only [he] using hp ∅ 0 (Finset.notMem_empty _) F C (by simpa only [pow_one] using hF) hc
  · intro k hk
    obtain ⟨C, hC⟩ := attachMoment_hasDerivWithinAt_of_inputs
      @rootScoreOff_hasDerivWithinAt @rootScoreOff_flux_bound_continuous_integral hL k hk hb
    exact ⟨C, fun A => ⟨Auxiliary928.from_right _ fun β hβ => ⟨_, (hC A).1 β hβ⟩, (hC A).2.2.1⟩⟩
  · intro F hF U x hx
    exact hp U x hx (fun _ => F) 1 (fun _ _ => by simpa only [one_mul, pow_one] using hF)
      (fun _ => continuousOn_const)
  · intro k hk F hF
    refine Auxiliary928.from_right _ fun β hβ => ⟨_, rootScore_hasDerivWithinAt hL k hk (F := F) 1
      ?_ ((ENNReal.coe_le_coe.mpr hβ).trans_lt hb)⟩
    simpa only [one_mul] using hF

open Auxiliary2965 (size)

private noncomputable def tail (L : ℕ) (b : ℝ≥0) (s : Set (Set Site)) :=
  ⨆ (β : ℝ≥0) (_ : β ≤ b), ∫⁻ ω in {ω | cluster ω 0 ∈ s},
    size (cluster ω 0) ∂percolationMeasure L β

private def far (n : ℕ) : Set (Set Site) := {A | ∃ y ∈ A, ∃ i, (n : ℤ) < |y i|}
private def large (n : ℕ) : Set (Set Site) := {A | (n : ℝ≥0∞) ≤ size A}

private theorem tail_bound (w : Auxiliary928.Window L b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    (s : Set (Set Site)) :
    (∑' A : Finset Site, percolationMeasure L t.toNNReal {ω | cluster ω 0 = (A : Set Site)} *
      s.indicator size A) ≤ tail L b s := by
  rw [← lintegral_comp_cluster_eq_tsum (w.sc ht) (s.indicator size)]
  refine le_trans ?_ (le_iSup₂ (f := fun (β : ℝ≥0) (_ : β ≤ b) =>
    ∫⁻ ω in {ω | cluster ω 0 ∈ s}, size (cluster ω 0) ∂percolationMeasure L β)
    t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
  exact lintegral_indicator_le (fun ω => size (cluster ω 0)) {ω | cluster ω 0 ∈ s}

private theorem continuous_sandwich {X : Type} [TopologicalSpace X] (f : X → ℝ≥0∞)
    (g : ℕ → X → ℝ≥0∞) (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ n, Continuous (g n)) (h : ∀ n x, g n x ≤ f x ∧ f x ≤ g n x + e n) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hh : Tendsto (fun n => a + e n) atTop (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add he
    obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds ha)).exists
    have hlt : a < g n x := lt_of_not_ge fun hle =>
      hn.not_ge ((h n x).2.trans (add_le_add_left hle _))
    exact ((hg n).continuousAt.eventually (lt_mem_nhds hlt)).mono fun y hy =>
      lt_of_lt_of_le hy (h n y).1
  · intro a ha
    have hh : Tendsto (fun n => f x + e n) atTop (𝓝 (f x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := f x)).add he
    obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds ha)).exists
    have hlt : g n x + e n < a := lt_of_le_of_lt (add_le_add_left (h n x).1 _) hn
    exact (((hg n).add continuous_const).continuousAt.eventually (gt_mem_nhds hlt)).mono
      fun y hy => lt_of_le_of_lt (h n y).2 hy

private theorem cover (n : ℕ) (A : Finset Site)
    (h : A ∉ ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).powerset.filter
      fun B => B.card < n)) : (A : Set Site) ∈ far n ∨ (A : Set Site) ∈ large n := by
  by_cases hc : A.card < n
  · left
    by_contra hn
    apply h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy => Finset.mem_Icc.mpr ?_, hc⟩
    have hh (i : Fin 6) := abs_le.mp (le_of_not_gt fun hl => hn ⟨y, hy, i, hl⟩ :
      |y i| ≤ (n : ℤ))
    exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  · right
    change (n : ℝ≥0∞) ≤ ((A : Set Site).encard : ℝ≥0∞)
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Nat.cast_le] using
      (not_lt.mp hc)

-- The retained finite root clusters have all sites in the box and fewer than n sites.
-- Both discarded tails are uniform in intensity and independent of the extra parameters.
private theorem box_transfer {X : Type} [TopologicalSpace X] (w : Auxiliary928.Window L b)
    (htail : Tendsto (fun n => tail L b (far n) + tail L b (large n)) atTop (𝓝 0))
    (t : X → ℝ) (ht : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (F : X → Set Site → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hF : ∀ x (A : Finset Site), F x A ≤ C)
    (hc : ∀ A : Finset Site, Continuous fun x => F x A) :
    Continuous fun x => volumeBiased L (t x).toNNReal (F x) := by
  classical
  let μ := fun x => percolationMeasure L (t x).toNNReal
  let p := fun (x : X) (A : Finset Site) => μ x {ω | cluster ω 0 = (A : Set Site)}
  let a := fun (x : X) (A : Finset Site) => p x A * (size A * F x A)
  let S := fun n : ℕ => (Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).powerset.filter
    fun B => B.card < n
  have hterm (A : Finset Site) : Continuous fun x => a x A := by
    have hp : Continuous fun x => p x A := by
      simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        p, μ] using ENNReal.continuous_ofReal.comp ((w.probability A).comp_continuous ht hw)
    have hs : size A ≠ ⊤ := by simp [size]
    exact hp.ennreal_mul ((ENNReal.continuous_const_mul hs).comp (hc A))
      (fun x => .inr (ENNReal.mul_ne_top hs (ne_top_of_le_ne_top hC (hF x A))))
      (fun x => .inr (measure_ne_top _ _))
  have hsum : Continuous fun x => ∑' A, a x A := by
    refine continuous_sandwich _ (fun n x => ∑ A ∈ S n, a x A)
      (fun n => (tail L b (far n) + tail L b (large n)) * C)
      (by simpa using ENNReal.Tendsto.mul_const htail (.inr hC))
      (fun n => continuous_finsetSum _ fun A _ => hterm A) ?_
    intro n x
    refine ⟨sum_le_tsum _, ?_⟩
    let d := fun (s : Set (Set Site)) (A : Finset Site) => p x A * s.indicator size A
    have hbound : (∑' A, d (far n) A) + (∑' A, d (large n) A) ≤
        tail L b (far n) + tail L b (large n) :=
      add_le_add (tail_bound w (hw x) _) (tail_bound w (hw x) _)
    refine le_trans ?_ (add_le_add_right (mul_le_mul_left hbound C) _)
    rw [← tsum_add, ← ENNReal.tsum_mul_right,
      sum_eq_tsum_indicator (a x) (S n), ← tsum_add]
    refine tsum_le_tsum fun A => ?_
    by_cases ha : A ∈ S n
    · exact le_add_right (le_of_eq (Set.indicator_of_mem ha _).symm)
    rw [Set.indicator_of_notMem ha, zero_add]
    have hh : p x A * size A ≤ d (far n) A + d (large n) A := by
      rcases cover n A ha with h | h
      · exact le_add_right (le_of_eq (by simp only [d, Set.indicator_of_mem h]))
      · exact le_add_left (le_of_eq (by simp only [d, Set.indicator_of_mem h]))
    unfold a
    rw [← mul_assoc]
    exact mul_le_mul' hh (hF x A)
  have hχ : Continuous fun x => susceptibility L (t x).toNNReal := by
    refine (ENNReal.continuous_ofReal.comp ((w.chi).comp_continuous ht hw)).congr ?_
    intro x
    simp only [Function.comp_apply, chiReal_coe]
    exact (ENNReal.ofReal_toReal (susceptibility_lt_top (w.sc (hw x))).ne)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := ENNReal.Tendsto.div (hsum.tendsto x)
    (.inr (Auxiliary265.susceptibility_ne_zero' _ _)) (hχ.tendsto x)
    (.inl (susceptibility_lt_top (w.sc (hw x))).ne)
  have he (y : X) : volumeBiased L (t y).toNNReal (F y) =
      (∑' A, a y A) / susceptibility L (t y).toNNReal := by
    rw [volumeBiased, lintegral_comp_cluster_eq_tsum (w.sc (hw y)) (fun A => size A * F y A)]
  simp_rw [he]
  exact h

open Auxiliary2965 (Config)

private theorem fixed_measure {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {L p : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x : Site)
    {I : Set X} {F : X → Set Site → ℂ} {C : ℝ}
    (hF : ∀ t ∈ I, ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * (size A).toReal ^ p)
    (hcont : ∀ A : Finset Site, ContinuousOn (fun t => F t A) I) :
    (∀ t ∈ I, Integrable (fun ω => F t (cluster (closeAt U ω) x)) (percolationMeasure L β)) ∧
      ContinuousOn (fun t => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L β) I := by
  classical
  let K := fun ω : Config => cluster (closeAt U ω) x
  have hsub (ω : Config) : K ω ⊆ cluster ω x := cluster_mono (Auxiliary13.closeAt_le U ω) x
  have hfin : ∀ᵐ ω ∂percolationMeasure L β, (K ω).Finite :=
    (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω => (hω x).subset (hsub ω)
  have hm (t : X) : AEStronglyMeasurable (fun ω => F t (K ω)) (percolationMeasure L β) := by
    let g : Option (Finset Site) → ℂ := fun o => o.elim 0 (fun A => F t A)
    have hg := (measurable_of_countable g).comp
      ((Auxiliary45.measurable_finiteCluster x).comp (measurable_closeAt U))
    refine hg.aestronglyMeasurable.congr ?_
    filter_upwards [hfin] with ω hω
    change (cluster (closeAt U ω) x).Finite at hω
    simp [Function.comp_def, g, Auxiliary45.finiteCluster, hω, K]
  have hpow : (∫⁻ ω, size (K ω) ^ p ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun ω => size (cluster ω x) ^ p) ?_) ?_
    · intro ω
      exact pow_le_pow_left' (ENat.toENNReal_mono (Set.encard_mono (hsub ω))) p
    · rw [Auxiliary818.lintegral_size_pow]
      exact volumeMoment_lt_top hβ p
  have hmeas : Measurable (fun ω => size (K ω) ^ p) :=
    ((Auxiliary2965.measurable_size x).comp (measurable_closeAt U)).pow_const p
  let bound := fun ω => C * (size (K ω)).toReal ^ p
  have hi : Integrable bound (percolationMeasure L β) := by
    simpa only [bound, ENNReal.toReal_pow] using
      (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hpow.ne).const_mul C
  have hbound (t : X) (ht : t ∈ I) :
      ∀ᵐ ω ∂percolationMeasure L β, ‖F t (K ω)‖ ≤ bound ω :=
    hfin.mono fun ω hω => hF t ht _ hω ⟨x, mem_cluster_self _ _⟩
  refine ⟨fun t ht => hi.mono' (hm t) (hbound t ht),
    continuousOn_of_dominated (fun t _ => hm t) hbound hi ?_⟩
  filter_upwards [hfin] with ω hω
  simpa only [Set.Finite.coe_toFinset] using hcont hω.toFinset

private theorem joint_score {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    (w : Auxiliary928.Window L b) (t : X → ℝ) (ht : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (U : Finset Site) (y : Site) (hy : y ∉ U)
    (F : X → Set Site → ℂ) (C : ℝ)
    (hF : ∀ x, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F x A‖ ≤ C * (size A).toReal)
    (hc : ∀ A : Finset Site, Continuous fun x => F x A) :
    Continuous fun x => ∫ ω, F x (cluster (closeAt U ω) y) ∂percolationMeasure L (t x).toNNReal := by
  let S := fun s x => ∫ ω, F x (cluster (closeAt U ω) y) ∂percolationMeasure L (t s).toNNReal
  have hfixed (s : X) := fixed_measure (w.sc (hw s)) U y (p := 1) (C := C) (F := F)
    (I := univ) (fun x _ => by simpa only [pow_one] using hF x) (fun A => (hc A).continuousOn)
  obtain ⟨D, hD⟩ := rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hzero : Tendsto (fun x => (D * C + D * C) * |t x - t s|) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (show Continuous (fun x => (D * C + D * C) * |t x - t s|) by fun_prop).tendsto s
  have hd : Tendsto (fun x => dist (S x x) (S s x)) (𝓝 s) (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hzero
    have hproj (π : ℂ →L[ℝ] ℝ) (hπ : ∀ z, |π z| ≤ ‖z‖) :
        |π (S x x - S s x)| ≤ D * C * |t x - t s| := by
      have hf := hD C (fun A => π (F x A)) (fun A ha hne => by
        rw [Real.norm_eq_abs, pow_one]
        exact (hπ _).trans (hF x A ha hne)) U y hy
      rw [map_sub, ← Real.norm_eq_abs]
      unfold S
      rw [← π.integral_comp_comm ((hfixed x).1 x trivial),
        ← π.integral_comp_comm ((hfixed s).1 x trivial)]
      exact Auxiliary925.score_bound hf.1 hf.2.2.2 (hw s) (hw x)
    rw [dist_eq_norm, add_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
      (hproj Complex.reCLM Complex.abs_re_le_norm) (hproj Complex.imCLM Complex.abs_im_le_norm))
  exact (tendsto_iff_of_dist hd).mpr ((continuousOn_univ.mp (hfixed s).2).tendsto s)

private abbrev Times (b : ℝ≥0) := ↥(Icc (0 : ℝ) b)

private theorem eta_cont (w : Auxiliary928.Window L b)
    (htail : Tendsto (fun n => tail L b (far n) + tail L b (large n)) atTop (𝓝 0))
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    Continuous fun t : Times b => volumeBiased L t.val.toNNReal (finLift fun A =>
      ENNReal.ofReal ((attachRate L t.val.toNNReal k A -
        volumeBiasedReal L t.val.toNNReal (finLift (attachRate L t.val.toNNReal k))) ^ 2)) := by
  obtain ⟨D, hD⟩ := w.inv_bound
  have hm := w.rate_mean k hk hk'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  refine box_transfer w htail Subtype.val continuous_subtype_val Subtype.property _
    (ENNReal.ofReal ((max D 0 + M) ^ 2)) ENNReal.ofReal_ne_top ?_ ?_
  · intro t A
    rw [finLift_coe]
    have hg := w.g_pos t.property
    have hn : 0 ≤ attachRate L t.val.toNNReal k A :=
      div_nonneg ENNReal.toReal_nonneg (mul_nonneg
        (mul_nonneg hg.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    have hA : ‖attachRate L t.val.toNNReal k A‖ ≤ max D 0 := by
      rw [Real.norm_of_nonneg hn]
      by_cases ha : A.Nonempty
      · have hh := first_second_attach_rate_bounds w.range (w.sc t.property) A ha
        refine le_trans ?_ ((hD _ t.property).trans (le_max_left _ _))
        interval_cases k
        · exact hh.1
        · exact hh.2.2
      · simp [Finset.not_nonempty_iff_eq_empty.mp ha, attachRate]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add hA (hM _ t.property))) 2
  · intro A
    simp only [finLift_coe]
    exact ENNReal.continuous_ofReal.comp
      ((((w.rate k hk A).sub hm).pow 2).comp_continuous continuous_subtype_val Subtype.property)

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    (w : Auxiliary928.Window L b) (t : X → ℝ) (ht : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (θ : X → Freq) (hθ : Continuous θ)

omit [FirstCountableTopology X] in
include hθ in
private theorem fourier (A : Finset Site) :
    Continuous fun x => fourierMark (θ x) A := by
  simp_rw [Auxiliary214.fourierMark_coe]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (mFourier i).continuous.comp hθ)

include w ht hw hθ

private theorem contact (A : Finset Site) :
    Continuous fun x => contactOperator L (t x).toNNReal (fourierMark (θ x)) A := by
  by_cases ha : A.card = 0
  · simp only [contactOperator, finLift_coe, ha, Nat.cast_zero, mul_zero, Complex.ofReal_zero,
      inv_zero, zero_mul]
    exact continuous_const
  let F (x : X) := finLift fun B => ∑ y ∈ B, mFourier y (θ x)
  have hF (x : X) (B : Set Site) (_ : B.Finite) (_ : B.Nonempty) :
      ‖F x B‖ ≤ 1 * (size B).toReal := by
    unfold F
    rw [← Auxiliary928.mark_mass, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      one_mul]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary265.norm_fourierMark_le _ _)
  have hf (B : Finset Site) : Continuous fun x => F x B := by
    simp only [F, finLift_coe]
    exact continuous_finsetSum _ fun i _ => (mFourier i).continuous.comp hθ
  have hd : Continuous fun x =>
      ((flowG L (t x).toNNReal * chiReal L (t x).toNNReal * A.card : ℝ) : ℂ)⁻¹ := by
    refine (Complex.continuous_ofReal.comp
      (((w.g.mul w.chi).mul_const (A.card : ℝ)).comp_continuous ht hw)).inv₀ ?_
    intro x
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (w.g_pos (hw x)).ne' (w.chi_pos (hw x)).ne') (Nat.cast_ne_zero.mpr ha))
  have hs := continuous_finsetSum (Auxiliary47.attachCandidatesOff L A) fun y _ =>
    (joint_score w t ht hw A y y.property F 1 hF hf).const_mul (attachWeight L A y : ℂ)
  exact (hd.mul hs).congr fun x => (Auxiliary928.contact_sum (w.sc (hw x)) (θ x) A).symm

omit hθ in
private theorem root_joint (F : X → Set Site → ℂ) (C : ℝ)
    (hF : ∀ x, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F x A‖ ≤ C * (size A).toReal)
    (hc : ∀ A : Finset Site, Continuous fun x => F x A) :
    Continuous fun x => ∫ ω, F x (cluster ω 0) ∂percolationMeasure L (t x).toNNReal := by
  have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simpa only [he] using joint_score w t ht hw ∅ 0 (Finset.notMem_empty _) F C hF hc

private theorem phi_joint : Continuous fun x => phi L (t x).toNNReal (θ x) := by
  have h := root_joint w t ht hw (fun x B =>
    (((size B).toReal * ‖fourierMark (θ x) B‖ ^ 2 : ℝ) : ℂ)) 1
    (fun x B _ _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
        one_mul]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pow_le_one₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le _ _)))
    (fun B => Complex.continuous_ofReal.comp (continuous_const.mul ((fourier θ hθ B).norm.pow 2)))
  have hr := Complex.continuous_re.comp h
  simp only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] at hr
  exact (hr.div (w.chi.comp_continuous ht hw) (fun x => (w.chi_pos (hw x)).ne')).congr
    fun x => fourier_mark_norm (w.sc (hw x)) (θ x)

private theorem rayleigh : Continuous fun x => markRayleigh L (t x).toNNReal (θ x) := by
  obtain ⟨C, hC⟩ := w.inv_bound
  have h := root_joint w t ht hw (fun x B => ((size B).toReal : ℂ) *
    (conj (fourierMark (θ x) B) * contactOperator L (t x).toNNReal (fourierMark (θ x)) B)) C
    (by
      intro x B _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        norm_mul, RCLike.norm_conj, mul_comm]
      have hu := Auxiliary214.norm_contactOperator_fourierMark_le w.range (w.sc (hw x)) (θ x) B
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) (Auxiliary265.norm_fourierMark_le _ _)).trans
          (hu.trans (hC _ (hw x)))) ENNReal.toReal_nonneg)
    (fun A => continuous_const.mul ((continuous_star.comp (fourier θ hθ A)).mul
      (contact w t ht hw θ hθ A)))
  refine (h.div (Complex.continuous_ofReal.comp (w.chi.comp_continuous ht hw))
    (fun x => Complex.ofReal_ne_zero.mpr (w.chi_pos (hw x)).ne')).div
    (Complex.continuous_ofReal.comp (phi_joint w t ht hw θ hθ)) ?_
  intro x
  have hp := phi_bounds w.range (w.sc (hw x)) (θ x)
  exact Complex.ofReal_ne_zero.mpr (hp.2.2.1.trans_le hp.2.2.2).ne'

private theorem mark [CompactSpace X]
    (htail : Tendsto (fun n => tail L b (far n) + tail L b (large n)) atTop (𝓝 0)) :
    Continuous fun x => markVariance L (t x).toNNReal (θ x) := by
  obtain ⟨D, hD⟩ := w.inv_bound
  have he (z : ℂ) : (‖z‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := (Auxiliary214.ofReal_norm_sq z).symm
  have hr := rayleigh w t ht hw θ hθ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  refine box_transfer w htail t ht hw _
    (ENNReal.ofReal ((D + M) ^ 2)) ENNReal.ofReal_ne_top ?_ ?_
  · intro x A
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    have hc := Auxiliary214.norm_contactOperator_fourierMark_le w.range (w.sc (hw x)) (θ x) A
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hc.trans (hD _ (hw x))) ?_)) 2
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le _ _)).trans
      (hM x trivial)
  · intro A
    simp_rw [he]
    exact ENNReal.continuous_ofReal.comp
      (((contact w t ht hw θ hθ A).sub (hr.mul (fourier θ hθ A))).norm.pow 2)

omit ht hw hθ in
private theorem budget
    (htail : Tendsto (fun n => tail L b (far n) + tail L b (large n)) atTop (𝓝 0)) :
    Continuous fun x : Times b => eta1 L x.val.toNNReal + eta2 L x.val.toNNReal +
      (⨆ θ, markVariance L x.val.toNNReal θ) := by
  refine ((eta_cont w htail 1 le_rfl (by decide)).add
    (eta_cont w htail 2 (by decide) le_rfl)).add ?_
  have h := mark w (fun x : Times b × Freq => x.1.val)
    (continuous_subtype_val.comp continuous_fst) (fun x => x.1.property)
    Prod.snd continuous_snd htail
  simpa only [image_univ, iSup] using
    (isCompact_univ.continuous_sSup (f := fun (x : Times b) θ =>
      markVariance L x.val.toNNReal θ) h)

end Z6.Auxiliary851
end

public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary851
open Common.ParametricScore

/-- Exclude a least bad intensity on each compact subcritical interval. The two tails are precisely
the degree-one cases used for the variance transfer. -/
theorem first_exit {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hbox : Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β) atTop (𝓝 0))
    (hui : Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 1},
          ((cluster ω 0).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β) atTop (𝓝 0))
    (δ M : ℝ) :
    let strict (β : ℝ≥0) : Prop :=
      let lam := flowLambda L β
      |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
      |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
      flowB L β < M
    (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      (∀ a : ℝ≥0, a < β → entryS0 L ≤ flowTime L a → strict a) → strict β) →
    ∀ β : ℝ≥0, β ≤ b → entryS0 L ≤ flowTime L β → strict β := by
  intro strict step
  have w := makeWindow hL hb
  have ht : Tendsto (fun n => tail L b (far n) + tail L b (large n)) atTop (𝓝 0) := by
    simpa only [pow_one, add_zero] using! hbox.add hui
  have hvar := budget w ht
  have hc := Auxiliary774.flowTime_contOn hL (a := 0) le_rfl
    (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by simpa using hb)
  let bad : Set (Times b) := {x | entryS0 L ≤ flowTime L x.val ∧ ¬strict x.val.toNNReal}
  have hclosed : IsClosed bad := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro x hx
    by_cases hs : entryS0 L ≤ flowTime L x.val
    · have hstrict : strict x.val.toNNReal := by_contra fun h => hx ⟨hs, h⟩
      have hx0 : 0 < x.val := by
        refine lt_of_le_of_ne x.property.1 fun he => ?_
        rw [← he, Auxiliary774.flowTime_zero] at hs
        exact (sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))).not_ge hs
      let W := {y : ℝ | 0 < y ∧ ENNReal.ofReal y < criticalIntensity L}
      have hn : W ∈ 𝓝 x.val := (isOpen_Ioi.inter
        (isOpen_lt ENNReal.continuous_ofReal continuous_const)).mem_nhds ⟨hx0, w.sc x.property⟩
      have lift (f : ℝ → ℝ) (hf : ContinuousOn f W) :
          ContinuousAt (fun y : Times b => f y.val) x :=
        (hf.continuousAt hn).comp continuous_subtype_val.continuousAt
      obtain ⟨hg, hv, hd, hB⟩ := flowRates_continuousOn hL
      have hl := lift _ (flowLambda_continuousOn hL)
      have hl0 := (flowLambda_pos hL hx0 (w.sc x.property)).ne'
      dsimp only [strict] at hstrict
      rw [Real.coe_toNNReal _ x.property.1] at hstrict
      obtain ⟨h1, h2, h3, h4, h5⟩ := hstrict
      have he1 := (((lift _ hg).div hl hl0).add_const 3).abs.eventually (gt_mem_nhds h1)
      have he2 := (((lift _ hv).div hl hl0).add_const 6).abs.eventually (gt_mem_nhds h2)
      have he3 := (((lift _ hd).div (hl.pow 2) (pow_ne_zero _ hl0)).add_const
        (21 / 2)).abs.eventually (gt_mem_nhds h3)
      have he4 := (hvar.tendsto x).eventually_lt (ENNReal.continuous_ofReal.continuousAt.comp
        hl).tendsto h4
      have he5 := (lift _ hB).eventually (gt_mem_nhds h5)
      filter_upwards [he1, he2, he3, he4, he5] with y hy1 hy2 hy3 hy4 hy5
      intro hy
      apply hy.2
      dsimp only [strict]
      rw [Real.coe_toNNReal _ y.property.1]
      exact ⟨hy1, hy2, hy3, hy4, hy5⟩
    · have he := (hc.comp_continuous continuous_subtype_val Subtype.property).continuousAt.eventually
        (gt_mem_nhds (lt_of_not_ge hs))
      exact he.mono fun _ hy h => hy.not_ge h.1
  intro β hβ hs
  by_contra hf
  have hne : bad.Nonempty := by
    refine ⟨⟨β, β.coe_nonneg, hβ⟩, hs, ?_⟩
    simpa only [Real.toNNReal_coe] using hf
  obtain ⟨x, hx, hmin⟩ := hclosed.isCompact.exists_isMinOn hne
    (continuous_subtype_val.continuousOn (f := fun x : Times b => x.val))
  apply hx.2
  apply step _ (w.sc x.property) (by rw [Real.coe_toNNReal _ x.property.1]; exact hx.1)
  intro a ha hs'
  by_contra hf'
  have ha' : (a : ℝ) < x.val := by
    simpa only [Real.coe_toNNReal _ x.property.1] using NNReal.coe_lt_coe.mpr ha
  let y : Times b := ⟨a, a.coe_nonneg, ha'.le.trans x.property.2⟩
  have hy : y ∈ bad := ⟨hs', by simpa only [y, Real.toNNReal_coe] using hf'⟩
  exact ha'.not_ge (hmin hy)

end Z6.Auxiliary851
end
