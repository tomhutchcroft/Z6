module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Analysis.EvenPower
import all Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Assembly.FutureVolumeSprinkling
import all Z6.Spatial.MarkProfileDerivativeBoundsAux
import all Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.CrudeSpatialThreeTermAux

/-! # Three-term spatial moment bound -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1190

open Set
open Auxiliary59 (Site Sample)
open Auxiliary103 (radial)

private noncomputable def mark (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (v : Site) :=
  susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞) ^ 2) *
    futureJoinProb L s t A v

private noncomputable def prodExp (L : ℕ) (s t : ℝ≥0) (A B : Finset Site)
    (f : Site → Site → Site → Site → ℝ≥0∞) :=
  ∑ u ∈ A, ∑ u' ∈ B, ∑' v : Site, ∑' w : Site,
    (mark L s t A v * mark L s t B w) * f u u' v w

private theorem exp_mono (L : ℕ) (s t : ℝ≥0) (A B : Finset Site)
    {f g : Site → Site → Site → Site → ℝ≥0∞}
    (h : ∀ u u' v w, f u u' v w ≤ g u u' v w) :
    prodExp L s t A B f ≤ prodExp L s t A B g :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ =>
    tsum_le_tsum fun v => tsum_le_tsum fun w => mul_le_mul_right (h u u' v w) _

private theorem exp_add (L : ℕ) (s t : ℝ≥0) (A B : Finset Site)
    (f g : Site → Site → Site → Site → ℝ≥0∞) :
    prodExp L s t A B (fun u u' v w => f u u' v w + g u u' v w) =
      prodExp L s t A B f + prodExp L s t A B g := by
  simp only [prodExp, mul_add, tsum_add, Finset.sum_add_distrib]

private theorem exp_mul (L : ℕ) (s t : ℝ≥0) (A B : Finset Site) (c : ℝ≥0∞)
    (f : Site → Site → Site → Site → ℝ≥0∞) :
    prodExp L s t A B (fun u u' v w => c * f u u' v w) = c * prodExp L s t A B f := by
  simp only [prodExp, Finset.mul_sum, ← ENNReal.tsum_mul_left]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
    tsum_congr fun v => tsum_congr fun w => by ac_rfl

private theorem exp_sum (L : ℕ) (s t : ℝ≥0) (A B : Finset Site)
    (I : Finset ℕ) (f : ℕ → Site → Site → Site → Site → ℝ≥0∞) :
    prodExp L s t A B (fun u u' v w => ∑ k ∈ I, f k u u' v w) =
      ∑ k ∈ I, prodExp L s t A B (f k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [prodExp]
  | insert k I hk ih =>
    simp only [Finset.sum_insert hk, exp_add, ih]

private theorem mark_moment (L : ℕ) (s t : ℝ≥0) (p : ℕ) (A : Finset Site) :
    seedSpatialMoment L s t p A =
      ∑ u ∈ A, ∑' v : Site, mark L s t A v * radial p (v - u) := by
  simp only [seedSpatialMoment, Finset.mul_sum, ← ENNReal.tsum_mul_left, mark, radial]
  exact Finset.sum_congr rfl fun u _ => tsum_congr fun v => by ac_rfl

private theorem exp_radial (L : ℕ) (s t : ℝ≥0) (A B : Finset Site) (i j : ℕ) :
    prodExp L s t A B (fun u u' v w => radial i (v - u) * radial j (w - u')) =
      seedSpatialMoment L s t i A * seedSpatialMoment L s t j B := by
  rw [mark_moment L s t i A, mark_moment L s t j B, Finset.sum_mul]
  unfold prodExp
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun v => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by ring

private noncomputable def earlier (p : ℕ) (A B : Finset Site) :=
  ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))⁻¹ * ∑ u ∈ A, ∑ u' ∈ B, radial p (u - u')

private theorem mark_zero (L : ℕ) (s t : ℝ≥0) (A : Finset Site) :
    seedSpatialMoment L s t 0 A = (A.card : ℝ≥0∞) * ∑' v, mark L s t A v := by
  simp [mark_moment, radial, nsmul_eq_mul]

private theorem exp_earlier (L : ℕ) (s t : ℝ≥0) (A B : Finset Site)
    (ha : A.Nonempty) (hb : B.Nonempty) (p : ℕ) :
    prodExp L s t A B (fun u u' _ _ => radial p (u - u')) =
      seedSpatialMoment L s t 0 A * seedSpatialMoment L s t 0 B * earlier p A B := by
  have hc0 : (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast ha.card_ne_zero
    · exact_mod_cast hb.card_ne_zero
  have hct : (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  unfold prodExp earlier
  rw [mark_zero, mark_zero]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← Finset.mul_sum]
  calc
    _ = (∑' v, mark L s t A v) * (∑' w, mark L s t B w) *
        (∑ u ∈ A, ∑ u' ∈ B, radial p (u - u')) := by ac_rfl
    _ = _ := by
      symm
      calc
        _ = (((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞)) *
            ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))⁻¹) *
            ((∑' v, mark L s t A v) * (∑' w, mark L s t B w) *
              (∑ u ∈ A, ∑ u' ∈ B, radial p (u - u'))) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]

private noncomputable def scale (L : ℕ) (s t : ℝ≥0) (A B : Finset Site) :=
  susceptibility L s ^ 2 / (susceptibility L t ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))

private theorem exp_terminal (L : ℕ) (s t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site)
    (ha : A.Nonempty) (hb : B.Nonempty) (p : ℕ) :
    prodExp L s t A B (fun _ _ v w => radial p (v - w)) =
      ∑' v : Site, ∑' w : Site, radial p (v - w) *
        (scale L s t A B * futureJoinProb L s t A v * futureJoinProb L s t B w) := by
  let a : ℝ≥0∞ := A.card
  let b : ℝ≥0∞ := B.card
  let x := susceptibility L s
  let y := susceptibility L t
  have ha₀ : a ≠ 0 := by
    change (A.card : ℝ≥0∞) ≠ 0
    exact_mod_cast ha.card_ne_zero
  have hb₀ : b ≠ 0 := by
    change (B.card : ℝ≥0∞) ≠ 0
    exact_mod_cast hb.card_ne_zero
  have haT : a ≠ ⊤ := ENNReal.natCast_ne_top _
  have hbT : b ≠ ⊤ := ENNReal.natCast_ne_top _
  have hyT : y ≠ ⊤ := (susceptibility_lt_top ht).ne
  simp only [prodExp, Finset.sum_const, nsmul_eq_mul]
  change a * (b * _) = _
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => tsum_congr fun w => ?_
  change a * (b * ((x / (y * a ^ 2) * futureJoinProb L s t A v) *
    (x / (y * b ^ 2) * futureJoinProb L s t B w) * radial p (v - w))) =
      radial p (v - w) * ((x ^ 2 / (y ^ 2 * a * b)) *
        futureJoinProb L s t A v * futureJoinProb L s t B w)
  simp only [pow_two, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.mul_ne_top haT haT)) (Or.inl hyT),
    ENNReal.mul_inv (Or.inr (ENNReal.mul_ne_top hbT hbT)) (Or.inl hyT),
    ENNReal.mul_inv (Or.inr hbT) (Or.inl (ENNReal.mul_ne_top (ENNReal.mul_ne_top hyT hyT) haT)),
    ENNReal.mul_inv (Or.inr haT) (Or.inl (ENNReal.mul_ne_top hyT hyT)),
    ENNReal.mul_inv (Or.inr haT) (Or.inl haT),
    ENNReal.mul_inv (Or.inr hbT) (Or.inl hbT),
    ENNReal.mul_inv (Or.inr hyT) (Or.inl hyT)]
  calc
    _ = (a * a⁻¹) * (b * b⁻¹) *
        (radial p (v - w) * ((x * x * ((y⁻¹ * y⁻¹ * a⁻¹) * b⁻¹)) *
          futureJoinProb L s t A v * futureJoinProb L s t B w)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel ha₀ haT, ENNReal.mul_inv_cancel hb₀ hbT, one_mul, one_mul]

private theorem seedScore_le_exp {L : ℕ} {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (p : ℕ)
    (A B : Finset Site) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ v w : Site, scale L s t A B *
      ((percolationMeasure L t).prod (percolationMeasure L (t - s)))
        {q | v ∈ merged A B q ∧ w ∈ merged B A q ∧ merged A B q ≠ merged B A q} ≤
        scale L s t A B * futureJoinProb L s t A v * futureJoinProb L s t B w) :
    scale L s t A B * seedScore L s t p A B ≤
      prodExp L s t A B (fun _ _ v w => radial p (v - w)) := by
  classical
  let μ := (percolationMeasure L t).prod (percolationMeasure L (t - s))
  let E (v w : Site) :=
    {q : Sample | v ∈ merged A B q ∧ w ∈ merged B A q ∧ merged A B q ≠ merged B A q}
  have hE (v w : Site) : MeasurableSet (E v w) :=
    ((Auxiliary59.measurable_merged A B) (measurableSet_mem v)).inter
      (((Auxiliary59.measurable_merged B A) (measurableSet_mem w)).inter (Auxiliary59.measurable_distinct A B))
  have he (q : Sample) : score p (merged A B q) (merged B A q) =
      ∑' v, ∑' w, (E v w).indicator (fun _ => radial p (v - w)) q := by
    simp only [score, E, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [exp_terminal L s t ht A B ha hb, seedScore]
  simp_rw [he]
  rw [lintegral_tsum fun v => (Measurable.tsum fun w =>
    measurable_const.indicator (hE v w)).aemeasurable]
  simp_rw [lintegral_tsum fun w => (measurable_const.indicator (hE _ w)).aemeasurable,
    lintegral_indicator_const (hE _ _), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => tsum_le_tsum fun w => ?_
  calc
    _ = radial p (v - w) * (scale L s t A B * μ (E v w)) := by ring
    _ ≤ _ := mul_le_mul_right (h v w) _

private noncomputable def splitTerm (L : ℕ) (s t : ℝ≥0) (n : ℕ) (α C : ℝ) (A B : Finset Site) :=
  let H := seedSpatialMoment L s t
  (1 + ENNReal.ofReal α) * (H (2 * n) A * H 0 B + H 0 A * H (2 * n) B) +
    ENNReal.ofReal C * (H 0 A * H 0 B * earlier (2 * n) A B +
      ∑ k ∈ Finset.Icc 1 (n - 1), H (2 * k) A * H (2 * n - 2 * k) B)

private theorem split_norm (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, ∀ u u' v w : Site,
      radial (2 * n) (v - w) ≤
        (1 + ENNReal.ofReal α) * (radial (2 * n) (v - u) + radial (2 * n) (w - u')) +
        ENNReal.ofReal C * (radial (2 * n) (u - u') +
          ∑ k ∈ Finset.Icc 1 (n - 1), radial (2 * k) (v - u) * radial (2 * n - 2 * k) (w - u')) := by
  obtain ⟨C, hC⟩ := even_power_splitting (E := EuclideanSpace ℝ (Fin 6)) hn hα
  refine ⟨max C 0, fun u u' v w => ?_⟩
  have e : (v - u) + (u' - w) + (u - u') = v - w := by abel
  have h := hC (latticeEuclid (v - u)) (latticeEuclid (u' - w)) (latticeEuclid (u - u'))
  rw [← Auxiliary103.lattice_add, ← Auxiliary103.lattice_add, e,
    show u' - w = -(w - u') by abel, Auxiliary103.lattice_neg, norm_neg] at h
  have hm : 0 ≤ ‖latticeEuclid (u - u')‖ ^ (2 * n) +
      ∑ k ∈ Finset.Icc 1 (n - 1), ‖latticeEuclid (v - u)‖ ^ (2 * k) *
        ‖latticeEuclid (w - u')‖ ^ (2 * n - 2 * k) := by positivity
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left C 0) hm))
  have hen := ENNReal.ofReal_le_ofReal h'
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  have hf (k : ℕ) (_ : k ∈ Finset.Icc 1 (n - 1)) :
      0 ≤ ‖latticeEuclid (v - u)‖ ^ (2 * k) *
        ‖latticeEuclid (w - u')‖ ^ (2 * n - 2 * k) := by positivity
  simpa (disch := positivity) only [radial, ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg hf] using hen

private theorem exp_split (L : ℕ) (s t : ℝ≥0) (n : ℕ) (α C : ℝ) (A B : Finset Site)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ u u' v w : Site, radial (2 * n) (v - w) ≤
        (1 + ENNReal.ofReal α) * (radial (2 * n) (v - u) + radial (2 * n) (w - u')) +
        ENNReal.ofReal C * (radial (2 * n) (u - u') +
          ∑ k ∈ Finset.Icc 1 (n - 1), radial (2 * k) (v - u) * radial (2 * n - 2 * k) (w - u'))) :
    prodExp L s t A B (fun _ _ v w => radial (2 * n) (v - w)) ≤ splitTerm L s t n α C A B := by
  refine (exp_mono L s t A B h).trans_eq ?_
  rw [exp_add, exp_mul, exp_mul, exp_add, exp_add, exp_sum, exp_earlier L s t A B ha hb]
  have h0 (z : Site) : radial 0 z = 1 := by simp [radial]
  have h₁ := exp_radial L s t A B (2 * n) 0
  have h₂ := exp_radial L s t A B 0 (2 * n)
  simp only [h0, mul_one, one_mul] at h₁ h₂
  simp only [h₁, h₂, exp_radial, splitTerm]

private theorem den_eq {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) :
    den L b = ENNReal.ofReal (flowG L b) * susceptibility L b ^ 2 := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [den, ENNReal.ofReal_mul hG.le, ENNReal.ofReal_pow hχ.le,
    chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

private theorem scaled_transport {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hGs : 0 < flowG L s) (hGt : 0 < flowG L t)
    (p : ℕ) :
    ENNReal.ofReal (flowG L s / flowG L t) *
      pairFin L s (fun A B => scale L s t A B * seedScore L s t p A B) =
        ENNReal.ofReal (sigmaMoment L t p) := by
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  let X := susceptibility L s ^ 2
  let Y := susceptibility L t ^ 2
  let Gs := ENNReal.ofReal (flowG L s)
  let Gt := ENNReal.ofReal (flowG L t)
  let R := rawPair L t (score p)
  have hX₀ : X ≠ 0 := pow_ne_zero _ ((zero_lt_one.trans_le (one_le_susceptibility L s)).ne')
  have hY₀ : Y ≠ 0 := pow_ne_zero _ ((zero_lt_one.trans_le (one_le_susceptibility L t)).ne')
  have hXT : X ≠ ⊤ := ENNReal.pow_ne_top (susceptibility_lt_top hs).ne
  have hYT : Y ≠ ⊤ := ENNReal.pow_ne_top (susceptibility_lt_top ht).ne
  have hg₀ : Gs ≠ 0 := (ENNReal.ofReal_pos.mpr hGs).ne'
  have hgT : Gs ≠ ⊤ := ENNReal.ofReal_ne_top
  have htT : Gt ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale (A B : Finset Site) : scale L s t A B = (X / Y) / ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞)) := by
    change X / (Y * (A.card : ℝ≥0∞) * B.card) = _
    rw [mul_assoc]
    simp only [div_eq_mul_inv, ENNReal.mul_inv
      (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))
      (Or.inl hYT), mul_assoc]
  simp_rw [hscale]
  rw [pairFin_scaled hs (ENNReal.div_ne_top hXT hY₀), rawPair_transport hst ht,
    ← rawPair_eq_sigma hL ht hGt, ENNReal.ofReal_div_of_pos hGt, den_eq hs hGs, den_eq ht hGt]
  change Gs / Gt * (X / Y * (R / (Gs * X))) = R / (Gt * Y)
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hXT) (Or.inl hgT),
    ENNReal.mul_inv (Or.inr hYT) (Or.inl htT)]
  calc
    _ = (Gs * Gs⁻¹) * (X * X⁻¹) * (R * (Gt⁻¹ * Y⁻¹)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hg₀ hgT, ENNReal.mul_inv_cancel hX₀ hXT, one_mul, one_mul]

private theorem history_rate {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hsize : ⌈20 * c₀⁻¹⌉₊ ≤ L) (hist : EntryHistory L δ M c₀ K K' T)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (h₀ : entryS0 L / 2 ≤ flowTime L b)
    (hT : flowTime L b ≤ T) : |gRate L b| ≤ 1 / 2 := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hdata : (1 / 2 : ℝ) ≤ b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L := by
    by_cases ht : entryS0 L ≤ flowTime L b
    · exact Auxiliary269.lambda_le_of_stopped hL hist hb ht hT
    · have h := hist.2 b hb h₀ (le_of_not_ge ht)
      exact ⟨h.2.2.2.1, h.2.2.1⟩
  have hlambda := flowLambda_pos hL (by linarith only [hdata.1]) hb'
  have hcount : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hLc : L ≤ rangeCount L := by
    have := two_mul_le_rangeCount L
    omega
  have hlarge : 20 * c₀⁻¹ ≤ (rangeCount L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hsize.trans hLc)
  have hlambdasmall : flowLambda L b ≤ 1 / 20 := hdata.2.trans (by
    rw [entryJ, ← div_eq_mul_inv]
    exact (div_le_iff₀ hcount).mpr (by linarith only [hlarge]))
  have hp := (hist.1.2.2.2 b b.coe_nonneg hb' h₀ hT).1
  have hδ : δ ≤ 1e-5 := hist.1.2.1
  have hratio : |gRate L b / flowLambda L b| ≤ 10 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hp
    exact abs_le.mpr ⟨by linarith only [hl, hδ], by linarith only [hu, hδ]⟩
  rw [abs_div, abs_of_pos hlambda, div_le_iff₀ hlambda] at hratio
  linarith only [hratio, hlambdasmall]

private theorem delay_bound {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L s)
    (hstep : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L s)
    (p : ℕ) (hp : 2 ≤ p) {D : ℝ} (hD : 0 < D)
    (hseed : ∀ A : Finset Site, A.Nonempty →
      seedSpatialMoment L s t 0 A ≤ ENNReal.ofReal (D / flowG L s)) :
    let k := (2 : ℝ) ^ p / 2
    pairFin L s (fun A B => seedSpatialMoment L s t 0 A * seedSpatialMoment L s t 0 B *
      earlier p A B) ≤
      ENNReal.ofReal (D ^ 2 * (k * (k * (1 + 1) + 1)) * twoPointMoment L s p / flowG L s ^ 3) := by
  intro k
  let c := ENNReal.ofReal (D / flowG L s) ^ 2
  have hc : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := pairFin_mono hs (f := fun A B => seedSpatialMoment L s t 0 A *
    seedSpatialMoment L s t 0 B * earlier p A B)
    (g := fun A B => c / ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞)) *
      ∑ u ∈ A, ∑ u' ∈ B, radial p (u - u')) (fun A B ha hb _ => by
      have hf : seedSpatialMoment L s t 0 A * seedSpatialMoment L s t 0 B ≤ c := by
        dsimp only [c]
        rw [pow_two]
        exact mul_le_mul' (hseed A ha) (hseed B hb)
      simpa only [earlier, div_eq_mul_inv, mul_assoc] using
        mul_le_mul_left hf (((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))⁻¹ *
          ∑ u ∈ A, ∑ u' ∈ B, radial p (u - u')))
  rw [pairFin_scaled hs hc, liftPair_score_ae hs, rawPair_eq_sigma hL hs hG] at h
  refine h.trans ?_
  dsimp only [c]
  rw [← ENNReal.ofReal_pow (div_nonneg hD.le hG.le),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hB := Auxiliary1098.sigmaBound hL hs hstep p hp
  change sigmaMoment L s p ≤ k * (k * (1 + 1) + 1) * twoPointMoment L s p / flowG L s at hB
  refine (mul_le_mul_of_nonneg_left hB (sq_nonneg _)).trans_eq ?_
  field_simp [hG.ne']

end Auxiliary1190

open Auxiliary1190

set_option linter.unusedVariables false in
/-- The pointwise sprinkling bound supplies the seed-mass estimate throughout the history. -/
theorem crude_spatial_three_term_of_inputs
    (h_future_wired_seed_pair_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      (∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          let Site := Fin 6 → ℤ
          let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
          let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
          let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
          let scale := fun (A B : Finset Site) =>
            susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
          let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
            rootBracket L βs (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
          let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
            E (fun A B => finLift (fun A' => finLift (f A') B) A)
          let lower := fun A B => scale A B *
            ∫⁻ q in {q | merged A B q ≠ merged B A q},
              ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
          (∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
            (∀ u v : Site,
              scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
                merged A B q ≠ merged B A q} ≤
                scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
            ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
              scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
                (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
                scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
                  seedLaw {q | ∀ b, v b ∈ single B q}) ∧
          pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs)) ∧
        (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
          let Site := Fin 6 → ℤ
          let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
          let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
          let scale := fun (A B : Finset Site) =>
            susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
          let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
            rootBracket L βs (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
          let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
            E (fun A B => finLift (fun A' => finLift (f A') B) A)
          let lower := fun A B => scale A B *
            ∫⁻ q in {q | merged A B q ≠ merged B A q},
              ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
          let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
          let h := flowTime L βt - flowTime L βs
          pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
          pairFin (fun A B => upper A B - lower A B) ≤
            ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ)))))
    (h_crude_spatial_window_transport :
      ∀ (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
            EntryHistory L δ M c₀ K K' T →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
              flowTime L βt ≤ T →
            ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
              entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
              (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
                (rootBracket L βs (fun ω A =>
                    ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                      (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                        finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                          F A') (B : Set (Fin 6 → ℤ))) A) /
                  ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
                  volumeBiased L βs (finLift fun A =>
                    ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
              volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
                ENNReal.ofReal (2 * flowLambda L βt) ∧
              (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
              volumeBiased L βs (finLift fun A =>
                  ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
                ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
              ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
                seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
                  ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A)
    (h_range_le_corrLength_history :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
            EntryHistory L δ M c₀ K K' T →
            ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
              (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L βs) ∧
                corrLength L βs ≤ corrLength L βt)
    (h_entry_pivotal_pointwise_inequalities :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := interaction L
          let χ := chiReal L β
          let G := flowG L β
          let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
          let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
            | 0 => atom
            | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
          let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
          let μ := normalizedTwoPoint L β
          0 < G ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
          (∀ z, let f := fun b => τ b z
            let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
            DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
            Summable (fun w => τ β w * τ β (z - w)) ∧
            Summable (fun w => μ w * μ (z - w)) ∧
            Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
            Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
            derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
            sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
            timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
          (∀ a r : ℕ, 1 ≤ r → ∀ z,
            let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
            DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
            Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
            derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
              ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 < α)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ Cα : ℝ,
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        ENNReal.ofReal (sigmaMoment L βt (2 * n)) ≤
            ENNReal.ofReal (flowG L βs / flowG L βt) *
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                      (1 + ENNReal.ofReal α) *
              (seedSpatialMoment L βs βt (2 * n) A' * seedSpatialMoment L βs βt 0 B' +
                seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * n) B') +
            ENNReal.ofReal Cα *
              (seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n))) +
              ∑ k ∈ Finset.Icc 1 (n - 1),
                seedSpatialMoment L βs βt (2 * k) A' * seedSpatialMoment L βs βt (2 * n - 2 * k) B')) (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ∧
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n)))) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
            ENNReal.ofReal (C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3) := by
  classical
  obtain ⟨Cα, hCα⟩ := split_norm n hn α hα
  obtain ⟨D, hD, hsprinkle⟩ := future_volume_sprinkling (1 / 2) (by norm_num)
  obtain ⟨Nr, hrange⟩ := h_range_le_corrLength_history δ M c₀ K K' hc₀ hc₀1
  let k := (2 : ℝ) ^ (2 * n) / 2
  refine ⟨Cα, D ^ 2 * (k * (k * (1 + 1) + 1)),
    max Nr (max 1 ⌈20 * c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist s t hst ht hs₀ _ht₀ htT
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hsize : ⌈20 * c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hGs := (h_entry_pivotal_pointwise_inequalities L hL₁ s hs).1
  have hGt := (h_entry_pivotal_pointwise_inequalities L hL₁ t ht).1
  have hpair := ((h_future_wired_seed_pair_comparison δ M c₀ K K' hc₀ hc₀1).1
    L hL₁ s t hst.le ht).1
  have hr := (hrange L ((le_max_left _ _).trans hL) T hist s t hst.le ht hs₀ htT).1
  have hg (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) : |gRate L b| ≤ 1 / 2 := by
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
    exact history_rate hL₁ hsize hist hb
      (hs₀.trans (Auxiliary269.time_mono hsb (susceptibility_lt_top hb).ne))
      ((Auxiliary269.time_mono hbt (susceptibility_lt_top ht).ne).trans htT)
  have hseed (A : Finset (Fin 6 → ℤ)) (ha : A.Nonempty) :
      seedSpatialMoment L s t 0 A ≤ ENNReal.ofReal (D / flowG L s) := by
    have hspr := hsprinkle L hL₁ s t hst.le ht hg
    have h₀ := hspr.2.1 A ha
    rw [← ENNReal.ofReal_toReal h₀.1.ne]
    exact ENNReal.ofReal_le_ofReal (h₀.2.trans hspr.2.2.1)
  change ENNReal.ofReal (sigmaMoment L t (2 * n)) ≤
      ENNReal.ofReal (flowG L s / flowG L t) * pairFin L s (splitTerm L s t n α Cα) ∧
    pairFin L s (fun A B => seedSpatialMoment L s t 0 A * seedSpatialMoment L s t 0 B *
      earlier (2 * n) A B) ≤
      ENNReal.ofReal (D ^ 2 * (k * (k * (1 + 1) + 1)) * twoPointMoment L s (2 * n) / flowG L s ^ 3)
  refine ⟨?_, delay_bound hL₁ hs hGs hr (2 * n) (by omega) hD hseed⟩
  rw [← scaled_transport hL₁ hst.le ht hGs hGt]
  apply mul_le_mul_right
  apply pairFin_mono hs
  intro A B ha hb hab
  exact (seedScore_le_exp ht (2 * n) A B ha hb (hpair A B ha hb hab).1).trans
    (exp_split L s t n α Cα A B ha hb hCα)

end Z6

end
