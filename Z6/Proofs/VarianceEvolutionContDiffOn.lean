module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.RootScore
import Z6.Common.RootScoreFlux
import all Z6.Common.ParametricScoreDerivative
import Z6.Common.ParametricScoreContinuous
import all Z6.Common.VarianceBudgetLsc
import all Z6.Common.AttachMomentDerivative
import all Z6.Common.RootScoreComplex

/-!
# Continuous differentiability in quadratic evolution

First projections of eq:A-evolution and eq:eta-evolution.
On compact subcritical intervals the moving test in a root score is Lipschitz with a polynomial
weight. The uniform fixed-test flux bound therefore also controls variation of the flux caused by
changing the test.
-/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary872
noncomputable section
open Common.RootScore Common.ParametricScore

private abbrev Site := Fin 6 → ℤ
private abbrev Freq := UnitAddTorus (Fin 6)
private abbrev I (b : ℝ≥0) := Icc (0 : ℝ) b
private abbrev mass (A : Set Site) := (A.encard : ℝ≥0∞).toReal

variable {L : ℕ} {b : ℝ≥0}

private structure Window (L : ℕ) (b : ℝ≥0) : Prop where
  range : 1 ≤ L
  sub : (b : ℝ≥0∞) < criticalIntensity L
  pos : 0 < (b : ℝ)
  param : ∀ (F : ℝ → Set Site → ℝ) (C : ℝ),
    (∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F t A‖ ≤ C * mass A) →
    (∀ A : Finset Site, ContinuousOn (fun t => F t A) (I b)) →
    ContinuousOn (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal) (I b)

private theorem c1_of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f d : ℝ → E} (hb : 0 < (b : ℝ)) (hc : ContinuousOn d (I b))
    (hd : ∀ t ∈ I b, HasDerivWithinAt f (d t) (I b) t) : ContDiffOn ℝ 1 f (I b) := by
  have hu := uniqueDiffOn_Icc hb
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht => (hd t ht).differentiableWithinAt,
      hc.congr fun t ht => (hd t ht).derivWithin (hu t ht)⟩

-- The parametric derivative formula applies below the upper endpoint.
-- Extend to that endpoint using continuity of both the score and its derivative.
private theorem c1_left {f d : ℝ → ℝ} (hb : 0 < (b : ℝ))
    (hf : ContinuousOn f (I b)) (hc : ContinuousOn d (I b))
    (hd : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt f (d t) (Ici 0) t) :
    ContDiffOn ℝ 1 f (I b) := by
  apply c1_of_deriv hb hc
  rintro t ⟨ht, htb⟩
  rcases htb.eq_or_lt with rfl | h
  · have hdi (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt f (d x) x :=
      (hd x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ici_mem_nhds hx.1)
    have htend : Tendsto (fun x => deriv f x) (𝓝[<] (b : ℝ)) (𝓝 (d b)) := by
      have hl : 𝓝[<] (b : ℝ) ≤ 𝓝[I b] (b : ℝ) :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hb) Ioo_subset_Icc_self)
      refine ((hc b ⟨hb.le, le_rfl⟩).tendsto.mono_left hl).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with x hx using (hdi x hx).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (hdi x hx).differentiableAt.differentiableWithinAt)
      ((hf b ⟨hb.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT hb) htend).mono Icc_subset_Iic_self
  · exact (hd t ⟨ht, h⟩).mono Icc_subset_Ici_self

private def score (L : ℕ) (F : Set Site → ℝ) (t : ℝ) :=
  ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal

namespace Window

variable (w : Window L b)
include w

private theorem sc {t : ℝ} (ht : t ∈ I b) :
    (t.toNNReal : ℝ≥0∞) < criticalIntensity L := Auxiliary928.subcrit w.sub ht

private theorem flux :
    ∃ D : ℝ, ∀ (C : ℝ) (F : Set Site → ℝ),
      (∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ C * mass A) →
      ContinuousOn (derivWithin (score L F) (I b)) (I b) ∧
      ∀ t ∈ I b, ‖derivWithin (score L F) (I b) t‖ ≤ D * C := by
  obtain ⟨D, hD⟩ := rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub
  refine ⟨D, fun C F hF => ?_⟩
  have hF' : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ C * mass A ^ 1 := by
    simpa only [pow_one] using hF
  obtain ⟨hu, _, hc, _⟩ := hD C F hF' ∅ 0 (Finset.notMem_empty _)
  have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  have hd (t : ℝ) (ht : t ∈ I b) := rootScoreOff_hasDerivWithinAt w.range 1 le_rfl
    C hF' ∅ 0 (Finset.notMem_empty _) (w.sc ht)
  simp only [he] at hd hu hc
  have heq (t : ℝ) (ht : t ∈ I b) := by
    have h := hd t ht
    rw [Real.coe_toNNReal _ ht.1] at h
    exact (h.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc w.pos t ht)
  refine ⟨hc.congr heq, fun t ht => ?_⟩
  unfold score
  rw [heq t ht]
  exact hu t ht

-- Apply the fixed-test bound to the difference of two tests at the same intensity.
private theorem moving_flux (F F' : ℝ → Set Site → ℝ) (C : ℝ)
    (hF : ∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F t A‖ ≤ C * mass A)
    (hF' : ∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F' t A‖ ≤ C * mass A)
    (hd : ∀ A : Finset Site, ∀ t ∈ I b, HasDerivWithinAt (fun s => F s A) (F' t A) (I b) t) :
    ContinuousOn (fun t => derivWithin (score L (F t)) (I b) t) (I b) := by
  obtain ⟨D, hD⟩ := w.flux
  have hi (s : ℝ) (hs : s ∈ I b) (u : ℝ) (hu : u ∈ I b) :=
    Auxiliary926.integrable_score (w.sc hu) 1 C (F s) (by simpa only [pow_one] using hF s hs)
  have hdF (s : ℝ) (hs : s ∈ I b) (t : ℝ) (ht : t ∈ I b) :
      HasDerivWithinAt (score L (F s)) (derivWithin (score L (F s)) (I b) t) (I b) t := by
    have h := rootScore_hasDerivWithinAt w.range 1 le_rfl (F := F s) C
      (by simpa only [pow_one] using hF s hs) (w.sc ht)
    rw [Real.coe_toNNReal _ ht.1] at h
    exact (h.mono Icc_subset_Ici_self).differentiableWithinAt.hasDerivWithinAt
  intro s hs
  have hz : Tendsto (fun t => D * (C * ‖t - s‖)) (𝓝[I b] s) (𝓝 0) := by
    simpa using (show Continuous (fun t => D * (C * ‖t - s‖)) by fun_prop).continuousWithinAt
      (x := s) (s := I b) |>.tendsto
  refine (tendsto_iff_of_dist (f₂ := derivWithin (score L (F s)) (I b)) ?_).mpr
    ((hD C (F s) (hF s hs)).1 s hs)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with t ht
  let G := fun A => F t A - F s A
  have hg : ∀ A : Set Site, A.Finite → A.Nonempty → ‖G A‖ ≤ C * ‖t - s‖ * mass A := by
    intro A ha hn
    obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    rw [mul_right_comm]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd B)
      (fun u hu => hF' u hu B B.finite_toSet hn) (convex_Icc _ _) hs ht
  have he := ((hdF t ht t ht).sub (hdF s hs t ht)).congr_of_mem
    (f₁ := score L G) (fun u hu => (integral_sub (hi t ht u hu) (hi s hs u hu))) ht
  rw [dist_eq_norm, ← he.derivWithin (uniqueDiffOn_Icc w.pos t ht)]
  exact (hD _ G hg).2 t ht

private theorem root (F F' : ℝ → Set Site → ℝ) (C : ℝ)
    (hF : ∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F t A‖ ≤ C * mass A)
    (hF' : ∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F' t A‖ ≤ C * mass A)
    (hd : ∀ A : Finset Site, ∀ t ∈ I b, HasDerivWithinAt (fun s => F s A) (F' t A) (I b) t)
    (hc : ∀ A : Finset Site, ContinuousOn (fun t => F' t A) (I b)) :
    ContDiffOn ℝ 1 (fun t => score L (F t) t) (I b) := by
  apply c1_left w.pos (w.param F C hF fun A t ht => (hd A t ht).continuousWithinAt)
    ((w.moving_flux F F' C hF hF' hd).add (w.param F' C hF' hc))
  intro t ht
  have he := Real.coe_toNNReal _ ht.1
  have htb : t.toNNReal < b := (Real.toNNReal_lt_iff_lt_coe ht.1).mpr ht.2
  have h := rootScore_param_hasDerivWithinAt_of_inputs @rootScore_hasDerivWithinAt
    @rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub F F' C
    (by simpa only [pow_one] using hF) (by simpa only [pow_one] using hF') hd htb
  rw [he] at h
  have ht' : t ∈ I b := ⟨ht.1, ht.2.le⟩
  have hf := rootScore_hasDerivWithinAt w.range 1 le_rfl (F := F t) C
    (by simpa only [pow_one] using hF t ht') (w.sc ht')
  rw [he] at hf
  have heq := (hf.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc w.pos t ht')
  rw [← heq] at h
  exact h

private theorem moment (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ 1 (fun t : ℝ => (volumeMoment L t.toNNReal k).toReal) (I b) := by
  let F := fun A : Set Site => mass A ^ k
  have hF (A : Set Site) (_ : A.Finite) (_ : A.Nonempty) : ‖F A‖ ≤ 1 * mass A ^ k := by
    rw [one_mul, Real.norm_of_nonneg (show 0 ≤ F A from pow_nonneg ENNReal.toReal_nonneg _)]
  obtain ⟨_, h⟩ := rootScoreOff_flux_bound_continuous_integral w.range k hk w.sub
  have hc := (h 1 F hF ∅ 0 (Finset.notMem_empty _)).2.2.1
  have hd (t : ℝ) (ht : t ∈ I b) := rootScoreOff_hasDerivWithinAt w.range k hk
    1 hF ∅ 0 (Finset.notMem_empty _) (w.sc ht)
  have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simp only [he] at hc hd
  refine (c1_of_deriv (f := score L F) w.pos hc ?_).congr ?_
  · intro t ht
    have hh := hd t ht
    rw [Real.coe_toNNReal _ ht.1] at hh
    exact hh.mono Icc_subset_Ici_self
  intro t ht
  have hm := measurable_encard_cluster.pow_const k
  simpa only [volumeMoment, ENNReal.toReal_pow, score, F, mass] using
    (integral_toReal hm.aemeasurable (ae_lt_top hm (volumeMoment_lt_top (w.sc ht) k).ne)).symm

private theorem chi : ContDiffOn ℝ 1 (fun t : ℝ => chiReal L t.toNNReal) (I b) := by
  simpa only [volumeMoment_one, chiReal_coe] using w.moment 1 le_rfl

private theorem chi_pos {t : ℝ} (ht : t ∈ I b) : 0 < chiReal L t.toNNReal :=
  chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using w.sc ht)

private theorem attach (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (d : ℝ → Finset Site → ℝ), ∀ A : Finset Site,
      ContinuousOn (fun t => d t A) (I b) ∧
      ∀ t ∈ I b, HasDerivWithinAt (fun s : ℝ => (attachMoment L s.toNNReal A k).toReal)
        (d t A) (I b) t ∧ ‖d t A‖ ≤ C * A.card ∧
        ‖(attachMoment L t.toNNReal A k).toReal‖ ≤ C * A.card := by
  obtain ⟨C, hC⟩ := attachMoment_hasDerivWithinAt_of_inputs @rootScoreOff_hasDerivWithinAt
    @rootScoreOff_flux_bound_continuous_integral w.range k hk w.sub
  refine ⟨C, fun t A => derivWithin (fun s : ℝ => (attachMoment L s.toNNReal A k).toReal)
    (I b) t, fun A => ?_⟩
  obtain ⟨hd, hu, hv, hc⟩ := hC A
  have he (t : ℝ) (ht : t ∈ I b) := by
    have h := hd t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [Real.coe_toNNReal _ ht.1] at h
    exact h.mono (show I b ⊆ Ici 0 from Icc_subset_Ici_self)
  refine ⟨hc.congr fun t ht => (he t ht).derivWithin (uniqueDiffOn_Icc w.pos t ht), fun t ht => ?_⟩
  dsimp only
  rw [(he t ht).derivWithin (uniqueDiffOn_Icc w.pos t ht)]
  exact ⟨he t ht, hu t ht, hv t ht⟩

private theorem g : ContDiffOn ℝ 1 (fun t : ℝ => flowG L t.toNNReal) (I b) := by
  obtain ⟨C, d, hd⟩ := w.attach 1 le_rfl
  have h := w.root (fun t => finLift fun A => (attachMoment L t.toNNReal A 1).toReal)
    (fun t => finLift (d t)) C (by
      intro t ht A ha _
      obtain ⟨B, rfl⟩ := ha.exists_finset_coe
      simpa only [finLift_coe, mass, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast] using ((hd B).2 t ht).2.2)
    (by
      intro t ht A ha _
      obtain ⟨B, rfl⟩ := ha.exists_finset_coe
      simpa only [finLift_coe, mass, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast] using ((hd B).2 t ht).2.1)
    (fun A t ht => by simpa only [finLift_coe] using ((hd A).2 t ht).1)
    (fun A => by simpa only [finLift_coe] using (hd A).1)
  exact (h.div (w.chi.pow 2) (fun t ht => pow_ne_zero _ (w.chi_pos ht).ne')).congr
    fun t ht => by simp only [flowG, Auxiliary928.deriv_eq w.range (w.sc ht), Pi.div_apply, score]

end Window

-- Uniform bounds are required only on finite clusters.
private def Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ≥0) (F : ℝ → Set Site → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset Site, ∃ d : ℝ → E, ContinuousOn d (I b) ∧
    ∀ t ∈ I b, HasDerivWithinAt (fun s => F s A) (d t) (I b) t ∧
      ‖F t A‖ ≤ C ∧ ‖d t‖ ≤ C

namespace Regular
variable {E : Type} [NormedField E] [NormedAlgebra ℝ E] {F G : ℝ → Set Site → E}

private theorem congr (hf : Regular b F) (h : ∀ A : Finset Site, ∀ t ∈ I b, G t A = F t A) :
    Regular b G := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨d, hc, hd⟩ := hf A
  refine ⟨d, hc, fun t ht => ⟨((hd t ht).1.congr_of_mem (h A) ht), ?_⟩⟩
  rw [h A t ht]
  exact (hd t ht).2

private theorem scalar (hb : 0 < (b : ℝ)) {f : ℝ → E} (h : ContDiffOn ℝ 1 f (I b)) :
    Regular b (fun t _ => f t) := by
  obtain ⟨hf, hd⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb)).mp h
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨D, hd'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  exact ⟨max C D, (norm_nonneg _).trans ((hc 0 ⟨le_rfl, hb.le⟩).trans (le_max_left _ _)),
    fun _ => ⟨_, hd, fun t ht => ⟨(hf t ht).hasDerivWithinAt,
      (hc t ht).trans (le_max_left _ _), (hd' t ht).trans (le_max_right _ _)⟩⟩⟩

private theorem fixed (f : Set Site → E) (h : ∀ A, ‖f A‖ ≤ 1) :
    Regular b (fun _ => f) :=
  ⟨1, zero_le_one, fun A => ⟨fun _ => 0, continuousOn_const, fun t _ =>
    ⟨hasDerivWithinAt_const _ _ _, h A, by simp⟩⟩⟩

private theorem sub (hf : Regular b F) (hg : Regular b G) :
    Regular b (fun t A => F t A - G t A) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun A => ?_⟩
  obtain ⟨d, hc, hd⟩ := hf A
  obtain ⟨e, he, he'⟩ := hg A
  refine ⟨_, hc.sub he, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hd t ht
  obtain ⟨h₄, h₅, h₆⟩ := he' t ht
  exact ⟨h₁.fun_sub h₄, (norm_sub_le _ _).trans (add_le_add h₂ h₅),
    (norm_sub_le _ _).trans (add_le_add h₃ h₆)⟩

private theorem mul (hf : Regular b F) (hg : Regular b G) :
    Regular b (fun t A => F t A * G t A) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D + C * D, by positivity, fun A => ?_⟩
  obtain ⟨d, hc, hd⟩ := hf A
  obtain ⟨e, he, he'⟩ := hg A
  have cf : ContinuousOn (fun t => F t A) (I b) := fun t ht => (hd t ht).1.continuousWithinAt
  have cg : ContinuousOn (fun t => G t A) (I b) := fun t ht => (he' t ht).1.continuousWithinAt
  refine ⟨_, (hc.mul cg).add (cf.mul he), fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hd t ht
  obtain ⟨h₄, h₅, h₆⟩ := he' t ht
  have hm {x y : E} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x * y‖ ≤ C * D := by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) hC
  exact ⟨h₁.fun_mul h₄, (hm h₂ h₅).trans (le_add_of_nonneg_right (by positivity)),
    (norm_add_le _ _).trans (add_le_add (hm h₃ h₅) (hm h₂ h₆))⟩

private theorem map {F : ℝ → Set Site → ℂ} (hf : Regular b F) (l : ℂ →L[ℝ] ℝ) :
    Regular b (fun t A => l (F t A)) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨‖l‖ * C, by positivity, fun A => ?_⟩
  obtain ⟨d, hc, hd⟩ := hf A
  refine ⟨_, l.continuous.comp_continuousOn hc, fun t ht => ?_⟩
  obtain ⟨hh, h₁, h₂⟩ := hd t ht
  exact ⟨l.hasFDerivAt.comp_hasDerivWithinAt t hh, l.le_of_opNorm_le_of_le le_rfl h₁,
    l.le_of_opNorm_le_of_le le_rfl h₂⟩

private theorem norm_sq {F : ℝ → Set Site → ℂ} (hf : Regular b F) :
    Regular b (fun t A => ‖F t A‖ ^ 2) := by
  have hr := hf.map Complex.reCLM
  have hi := hf.map Complex.imCLM
  have hn := fixed (b := b) (fun _ => (-1 : ℝ)) (fun _ => by simp)
  refine ((hr.mul hr).sub (hn.mul (hi.mul hi))).congr fun A t _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

end Regular

namespace Window
variable (w : Window L b)
include w

private theorem weighted {F : ℝ → Set Site → ℝ} (hf : Regular b F) :
    ContDiffOn ℝ 1 (fun t => score L (fun A => mass A * F t A) t) (I b) := by
  obtain ⟨C, _, h⟩ := hf
  choose d hd using h
  refine w.root _ (fun t A => mass A * finLift (fun B => d B t) A) C ?_ ?_ ?_ ?_
  · intro t ht A ha _
    obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ mass B from ENNReal.toReal_nonneg), mul_comm]
    exact mul_le_mul_of_nonneg_right (((hd B).2 t ht).2.1) ENNReal.toReal_nonneg
  · intro t ht A ha _
    obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    rw [finLift_coe, norm_mul, Real.norm_of_nonneg (show 0 ≤ mass B from ENNReal.toReal_nonneg),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (((hd B).2 t ht).2.2) ENNReal.toReal_nonneg
  · intro A t ht
    rw [finLift_coe]
    exact ((hd A).2 t ht).1.const_mul _
  · intro A
    simp only [finLift_coe]
    exact continuousOn_const.mul (hd A).1

private theorem vb {F : ℝ → Set Site → ℝ} (hf : Regular b F) :
    ContDiffOn ℝ 1 (fun t : ℝ => volumeBiasedReal L t.toNNReal (F t)) (I b) :=
  (w.weighted hf).div w.chi fun _ ht => (w.chi_pos ht).ne'

private theorem vbComplex {F : ℝ → Set Site → ℂ} (hf : Regular b F) :
    ContDiffOn ℝ 1 (fun t : ℝ => volumeBiasedComplex L t.toNNReal (fun _ => F t)) (I b) := by
  have hr := Complex.ofRealCLM.contDiff.comp_contDiffOn (w.weighted (hf.map Complex.reCLM))
  have hi := Complex.ofRealCLM.contDiff.comp_contDiffOn (w.weighted (hf.map Complex.imCLM))
  refine ((hr.add (hi.mul (contDiffOn_const (c := Complex.I)))).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (w.chi.inv fun _ ht => (w.chi_pos ht).ne'))).congr ?_
  intro t ht
  obtain ⟨C, _, h⟩ := hf
  have hint := Auxiliary922.integrable_score (p := 1) (K := C) (F := fun A => (mass A : ℂ) * F t A)
    (w.sc ht) (by
      intro A ha _
      obtain ⟨B, rfl⟩ := ha.exists_finset_coe
      obtain ⟨_, _, hd⟩ := h B
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd t ht).2.1 ENNReal.toReal_nonneg) ∅ 0
  have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simp only [he] at hint
  unfold volumeBiasedComplex
  rw [← integral_re_add_im hint]
  simp [score, mass, div_eq_mul_inv]

private theorem rate :
    Regular b (fun t => finLift (attachRate L t.toNNReal 2)) := by
  have den := (w.g.mul (w.moment 2 (by decide))).inv (by
    intro t ht
    refine mul_ne_zero (Auxiliary243.flowG_pos w.range (w.sc ht)).ne' ?_
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq (w.sc ht)]
    exact mul_ne_zero (w.chi_pos ht).ne' (zero_lt_one.trans_le
      (one_le_zetaReal (by simpa only [ENNReal.ofReal_coe_nnreal] using w.sc ht))).ne')
  have raw : Regular b (fun t => finLift fun A =>
      (attachMoment L t.toNNReal A 2).toReal / A.card) := by
    obtain ⟨C, d, hd⟩ := w.attach 2 (by decide)
    refine ⟨max C 0, le_max_right _ _, fun A => ⟨fun t => d t A / A.card,
      (hd A).1.div_const _, fun t ht => ?_⟩⟩
    have bound (x : ℝ) (hx : ‖x‖ ≤ C * A.card) : ‖x / A.card‖ ≤ max C 0 := by
      by_cases ha : A.card = 0
      · simp [ha]
      rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ (by positivity)]
      exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    simp only [finLift_coe]
    obtain ⟨hh, hu, hv⟩ := (hd A).2 t ht
    exact ⟨hh.div_const _, bound _ hv, bound _ hu⟩
  refine (raw.mul (Regular.scalar w.pos den)).congr fun A t _ => ?_
  simp only [finLift_coe, attachRate, Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem eta : ContDiffOn ℝ 1 (fun t : ℝ => (eta2 L t.toNNReal).toReal) (I b) := by
  have hn : Regular b (fun t => finLift (centredD2 L t.toNNReal)) := by
    refine (w.rate.sub (Regular.scalar w.pos (w.vb w.rate))).congr fun A t _ => ?_
    simp only [finLift_coe, centredD2]
  refine (w.vb (hn.mul hn)).congr fun t ht => ?_
  rw [Auxiliary49.volumeBiasedReal_eq_toReal (w.sc ht) _ (fun _ => mul_self_nonneg _), eta2]
  congr 2
  funext A
  by_cases ha : A.Finite
  · obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    simp only [finLift_coe, sq]
  · simp [finLift, ha]

private theorem off_real (F : Set Site → ℝ) (hF : ∀ A, ‖F A‖ ≤ mass A) :
    ∃ D : ℝ, ∀ (A : Finset Site) (x : {x : Site // x ∉ A}), ∃ d : ℝ → ℝ,
      ContinuousOn d (I b) ∧ ∀ t ∈ I b, ‖d t‖ ≤ D ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, F (cluster (closeAt A ω) x)
        ∂percolationMeasure L s.toNNReal) (d t) (I b) t := by
  obtain ⟨D, hD⟩ := rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub
  have hu (B : Set Site) (_ : B.Finite) (_ : B.Nonempty) : ‖F B‖ ≤ 1 * mass B ^ 1 := by
    simpa only [one_mul, pow_one] using hF B
  refine ⟨D * 1, fun A x => ?_⟩
  obtain ⟨hv, _, hc, _⟩ := hD 1 F hu A x x.property
  refine ⟨_, hc, fun t ht => ⟨hv t ht, ?_⟩⟩
  have h := rootScoreOff_hasDerivWithinAt w.range 1 le_rfl 1 hu A x x.property (w.sc ht)
  rw [Real.coe_toNNReal _ ht.1] at h
  exact h.mono Icc_subset_Ici_self

private theorem off_complex (F : Set Site → ℂ) (hF : ∀ A, ‖F A‖ ≤ mass A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset Site) (x : {x : Site // x ∉ A}), ∃ d : ℝ → ℂ,
      ContinuousOn d (I b) ∧ ∀ t ∈ I b, ‖d t‖ ≤ D ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, F (cluster (closeAt A ω) x)
        ∂percolationMeasure L s.toNNReal) (d t) (I b) t := by
  obtain ⟨C, hc⟩ := w.off_real (fun A => (F A).re)
    (fun A => (Complex.abs_re_le_norm _).trans (hF A))
  obtain ⟨D, hd⟩ := w.off_real (fun A => (F A).im)
    (fun A => (Complex.abs_im_le_norm _).trans (hF A))
  refine ⟨max (C + D) 0, le_max_right _ _, fun A x => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hc A x
  obtain ⟨i, hi, hi'⟩ := hd A x
  refine ⟨fun t => (r t : ℂ) + i t * Complex.I,
    (Complex.continuous_ofReal.comp_continuousOn hr).add
      ((Complex.continuous_ofReal.comp_continuousOn hi).mul continuousOn_const),
    fun t ht => ⟨?_, ?_⟩⟩
  · refine (norm_add_le _ _).trans (le_trans ?_ (le_max_left _ _))
    simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using
      add_le_add (hr' t ht).1 (hi' t ht).1
  · refine ((hr' t ht).2.ofReal_comp.fun_add
      ((hi' t ht).2.ofReal_comp.mul_const Complex.I)).congr_of_mem (fun s hs => ?_) ht
    exact (integral_re_add_im (Auxiliary922.integrable_score (F := F) (K := 1) (p := 1)
      (w.sc hs) (fun B _ _ => by simpa only [one_mul, pow_one] using hF B) A x)).symm

-- Multiplying by Gχ leaves a finite sum of exterior scores divided by the cluster size.
private theorem contact (θ : Freq) :
    Regular b (fun t => contactOperator L t.toNNReal (fourierMark θ)) := by
  let F := finLift fun C => ∑ y ∈ C, mFourier y θ
  obtain ⟨D, hD, hd⟩ := w.off_complex F (by
    intro A
    unfold F
    rw [← Auxiliary928.mark_mass, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary265.norm_fourierMark_le θ A))
  let a := fun t : ℝ => flowG L t.toNNReal * chiReal L t.toNNReal
  have ha (t : ℝ) (ht : t ∈ I b) : a t ≠ 0 :=
    (mul_pos (Auxiliary243.flowG_pos w.range (w.sc ht)) (w.chi_pos ht)).ne'
  let T := fun t : ℝ => contactOperator L t.toNNReal (fourierMark θ)
  have raw : Regular b (fun t A => (a t : ℂ) * T t A) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn w.chi.continuousOn
    refine ⟨max K D, hD.trans (le_max_right _ _), fun A => ?_⟩
    choose d h using hd A
    let S := Auxiliary47.attachCandidatesOff L A
    let c := fun x : {x : Site // x ∉ A} => (attachWeight L A x : ℂ)
    refine ⟨fun t => (∑ x ∈ S, c x * d x t) / A.card,
      (continuousOn_finsetSum S fun x _ => (h x).1.const_mul (c x)).div_const _,
      fun t ht => ⟨?_, ?_, ?_⟩⟩
    · refine ((HasDerivWithinAt.fun_sum (u := S) fun x _ =>
        (((h x).2 t ht).2.const_mul (c x))).div_const _).congr_of_mem (fun s hs => ?_) ht
      dsimp only [T]
      rw [Auxiliary928.contact_sum (w.sc hs) θ A]
      change (a s : ℂ) * (((a s * A.card : ℝ) : ℂ)⁻¹ * _) = _
      rw [Complex.ofReal_mul (a s) (A.card : ℝ), Complex.ofReal_natCast, mul_inv, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha s hs)), one_mul,
        div_eq_inv_mul]
    · have hg := Auxiliary243.flowG_pos w.range (w.sc ht)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ a t from
        (mul_pos hg (w.chi_pos ht)).le)]
      refine (mul_le_mul_of_nonneg_left (Auxiliary214.norm_contactOperator_fourierMark_le w.range
        (w.sc ht) θ A) (mul_pos hg (w.chi_pos ht)).le).trans ?_
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
      exact (le_abs_self _).trans ((hK t ht).trans (le_max_left _ _))
    · by_cases ha' : A.card = 0
      · simpa only [ha', Nat.cast_zero, div_zero, norm_zero] using hD.trans (le_max_right K D)
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun x : {x : Site // x ∉ A} => D * attachWeight L A x)
        (fun x _ => ?_)).trans ?_)
      · rw [norm_mul, mul_comm, show ‖c x‖ = attachWeight L A x by
          simp only [c, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L A x)]]
        exact mul_le_mul_of_nonneg_right ((h x).2 t ht).1 (attachWeight_nonneg _ _ _)
      · rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (Auxiliary927.sum_attachWeight_le_card w.range A) hD).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hinv := Complex.ofRealCLM.contDiff.comp_contDiffOn ((w.g.mul w.chi).inv ha)
  refine ((Regular.scalar w.pos hinv).mul raw).congr fun A t ht => ?_
  change T t A = ((a t)⁻¹ : ℝ) * ((a t : ℂ) * T t A)
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ha t ht))]

private theorem mark (θ : Freq) :
    ContDiffOn ℝ 1 (fun t : ℝ => (markVariance L t.toNNReal θ).toReal) (I b) := by
  have hx := Regular.fixed (b := b) _ (Auxiliary265.norm_fourierMark_le θ)
  have hc := Regular.fixed (b := b) (fun A => conj (fourierMark θ A))
    (fun A => by rw [RCLike.norm_conj]; exact Auxiliary265.norm_fourierMark_le θ A)
  have hp : ContDiffOn ℝ 1 (fun t : ℝ => phi L t.toNNReal θ) (I b) :=
    (w.vb hx.norm_sq).congr fun t ht => (fourier_mark_norm (w.sc ht) θ).symm
  have hp' (t : ℝ) (ht : t ∈ I b) : phi L t.toNNReal θ ≠ 0 := by
    obtain ⟨_, _, h, h'⟩ := phi_bounds w.range (w.sc ht) θ
    exact (h.trans_le h').ne'
  have hr : ContDiffOn ℝ 1 (fun t : ℝ => markRayleigh L t.toNNReal θ) (I b) := by
    refine ((w.vbComplex (hc.mul (w.contact θ))).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hp.inv hp'))).congr fun t _ => ?_
    simp [markRayleigh, div_eq_mul_inv]
  have hn := (w.contact θ).sub ((Regular.scalar w.pos hr).mul hx)
  refine (w.vb hn.norm_sq).congr fun t ht => ?_
  rw [Auxiliary49.volumeBiasedReal_eq_toReal (w.sc ht) _ (fun _ => sq_nonneg _)]
  simp only [Auxiliary214.ofReal_norm_sq, markVariance, markResidual]
  rfl

end Window

private theorem on_window (hL : 1 ≤ L) {f : ℝ → ℝ}
    (h : ∀ b, Window L b → ContDiffOn ℝ 1 f (I b))
    (hp : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ (F : ℝ → Set Site → ℂ) (C : ℝ),
      (∀ t ∈ I b, ∀ A : Set Site, A.Finite → A.Nonempty → ‖F t A‖ ≤ C * mass A ^ 1) →
      (∀ A : Finset Site, ContinuousOn (fun t => F t A) (I b)) →
      ContinuousOn (fun t : ℝ => ∫ ω, F t (cluster (closeAt ∅ ω) 0)
        ∂percolationMeasure L t.toNNReal) (I b)) :
    ContDiffOn ℝ 1 f {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < criticalIntensity L} := by
  intro t ht
  obtain ⟨b, htb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht.2
  have hlt := (ENNReal.ofReal_lt_coe_iff ht.1).mp htb
  have w : Window L b := by
    refine ⟨hL, hb, ht.1.trans_lt hlt, fun F C hF hc => ?_⟩
    have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
    have hm := hp b hb (fun s A => (F s A : ℂ)) C
      (by simpa only [Complex.norm_real, pow_one] using hF)
      (fun A => Complex.continuous_ofReal.comp_continuousOn (hc A))
    simpa only [he, Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using
      Complex.continuous_re.comp_continuousOn hm
  apply (h b w t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds hlt)] with s hs hs' using ⟨hs.1, hs'.le⟩

end
end Auxiliary872
end Z6

public section
namespace Z6
open Common.ParametricScore Common.RootScore

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c1_of_inputs
    (h_rootScore_param_continuousOn : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Set.Icc 0 (b : ℝ))),
    ContinuousOn
      (fun t : ℝ => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (Set.Icc 0 (b : ℝ)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact Auxiliary872.on_window hL (fun _ w => w.mark θ)
    (fun b hb => h_rootScore_param_continuousOn L hL 1 le_rfl b hb ∅ 0 (Finset.notMem_empty _))

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c1 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact mark_variance_evolution_c1_of_inputs
    (@rootScore_param_continuousOn_of_inputs @rootScoreOff_flux_bound_continuous_integral)
    hL hβ θ

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c1_of_inputs
    (h_rootScore_param_continuousOn : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Set.Icc 0 (b : ℝ))),
    ContinuousOn
      (fun t : ℝ => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (Set.Icc 0 (b : ℝ)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact Auxiliary872.on_window hL (fun _ w => w.eta)
    (fun b hb => h_rootScore_param_continuousOn L hL 1 le_rfl b hb ∅ 0 (Finset.notMem_empty _))

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c1 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact second_attachment_variance_evolution_c1_of_inputs
    (@rootScore_param_continuousOn_of_inputs @rootScoreOff_flux_bound_continuous_integral)
    hL hβ

end Z6
