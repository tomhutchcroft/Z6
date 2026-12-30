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
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.WideBallOperatorTail
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh

/-!
# Operator profile on the wide ball

We use the scalar comparison at the terminal frequency and propagate a lower bound backwards by
the Fourier flow. This also handles windows that cross entry, without comparing the entry and
stopped frequency cutoffs. The two scalar error estimates and the Rayleigh estimate control the
parallel component.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1193

open Auxiliary386

private theorem coarse_norm {L : ℕ} (hL : 1 ≤ L) (p : Point L)
    (he : F22.operatorProfileError L p.1 p.2 ≤ ENNReal.ofReal (1 / 200)) :
    F22.clusterOperatorNorm L p.1 p.2 (block L p.1) ≤ ENNReal.ofReal 2 := by
  let a := F22.psiAtFrequency L p.1 p.2 ^ 2
  have ha : a ≤ 1 := by
    unfold a F22.psiAtFrequency
    rw [Auxiliary460.psi_eq]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have hn : ‖a • projOp hL p‖ ≤ a :=
    (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
      simp [a, projOp, uVec_norm, Real.norm_of_nonneg (sq_nonneg _)])
  unfold F22.operatorProfileError at he
  rw [norm_error hL p, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at he
  rw [norm_block hL p, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (norm_le_norm_sub_add (blockOp hL p) (a • projOp hL p)).trans
    ((add_le_add he (hn.trans ha)).trans (by norm_num))

private theorem window_operators {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : 0 < b)
    (hbc : (b : ℝ≥0∞) < criticalIntensity L)
    {Cb Ca Klook Cop : ℝ} (hop : EntryOperatorProfiles Cb Ca Klook Cop L)
    (hj : Cop * entryJ L ^ (1 / 288 : ℝ) ≤ 1 / 200)
    (hlo : entryS0 L / 2 ≤ flowTime L b)
    (hcoarse : entryS0 L ≤ flowTime L b →
      ∀ k, F22.operatorProfileError L b k ≤ ENNReal.ofReal (1 / 200))
    (k : UnitAddTorus (Fin 6)) :
    let p : Point L := (⟨b, hb, hbc⟩, k)
    F22.clusterOperatorNorm L b k (block L b) ≤ ENNReal.ofReal 2 ∧
    F22.clusterOperatorNorm L b k (fun f => perp p (block L b (perp p f))) ≤ 1 / 16 := by
  intro p
  have hcut : (1 / (1 + (30 : ℝ) ^ 2 / 12)) ^ 2 < 1 / 1000 := by norm_num
  rcases le_total (entryS0 L) (flowTime L b) with h | h
  · refine ⟨coarse_norm hL p (hcoarse h k), ?_⟩
    exact (le_iSup _ k).trans (Auxiliary1191.strict_of_error hL p (by norm_num) hcut (hcoarse h)).1.le
  · refine ⟨?_, (le_iSup _ k).trans (entry_operators hL p (by norm_num) hcut hj hop hlo h).1.le⟩
    have hstart : entryS0 L / 32 ≤ flowTime L b := by
      linarith only [hlo, Auxiliary269.one_le_entryS0 hL]
    refine (hop b hbc hstart h).2.2.2.2.2.1 k |>.trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]

private theorem slope_bound {L : ℕ} (hL : 1 ≤ L) (p : Point L) {m : ℝ}
    (hB : F22.clusterOperatorNorm L p.1 p.2 (block L p.1) ≤ ENNReal.ofReal 2)
    (herr : ‖clusterInner L p.1 (unitMark p) (block L p.1 (unitMark p)) -
      markRayleigh L p.1 p.2 ^ 2‖ ≤ (2 * m) / phi L p.1 p.2) :
    ((markRayleigh L p.1 p.2).re - 1) * phi L p.1 p.2 ≤ phi L p.1 p.2 + m := by
  obtain ⟨-, -, hp, hp'⟩ := phi_bounds hL p.1.property.2 p.2
  have hφ := hp.trans_le hp'
  rw [norm_block hL p, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hB
  have hb : ‖clusterInner L p.1 (unitMark p) (block L p.1 (unitMark p))‖ ≤ 2 := by
    rw [← Auxiliary1191.inner_block hL p]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [uVec_norm, one_mul]
    exact ((blockOp hL p).le_opNorm _).trans (by rw [uVec_norm, mul_one]; exact hB)
  let r := markRayleigh L p.1 p.2
  have hs : ‖r‖ ^ 2 ≤ 2 * m / phi L p.1 p.2 + 2 := by
    rw [← norm_pow]
    rw [norm_sub_rev] at herr
    exact (norm_le_norm_sub_add _ _).trans (add_le_add herr hb)
  have hsq := (le_div_iff₀ hφ).mp (sub_le_iff_le_add.mpr hs)
  have hr : 2 * r.re ≤ ‖r‖ ^ 2 + 1 := by
    linarith only [Complex.re_le_norm r, sq_nonneg (‖r‖ - 1)]
  linarith only [hsq, mul_le_mul_of_nonneg_right hr hφ.le, hφ]

/-- Propagate the terminal lower bound even when the window includes entry times. -/
private theorem backward {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {k : UnitAddTorus (Fin 6)} {m : ℝ}
    (hm : 0 < m)
    (hf : ∀ b ∈ Set.Icc s t, ((markRayleigh L b k).re - 1) * phi L b k ≤ phi L b k + m)
    (hlo : 2 * m ≤ Real.exp (-(flowTime L t - flowTime L s)) * phi L t k) :
    ∀ b ∈ Set.Icc s t, m ≤ phi L b k := by
  let f (x : ℝ) := phi L x.toNNReal k
  let w (x : ℝ) := Real.exp (flowTime L s - flowTime L x)
  let F (x : ℝ) := w x * (f x + m)
  have hd (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) :
      DifferentiableAt ℝ F x ∧ deriv F x ≤ 0 := by
    have hx₀ := (NNReal.coe_pos.mpr hs).trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    have hx' : x.toNNReal ∈ Set.Icc s t :=
      ⟨by simpa using Real.toNNReal_le_toNNReal hx.1, by simpa using Real.toNNReal_le_toNNReal hx.2⟩
    have hg := Auxiliary243.flowG_pos hL (β := x.toNNReal) hxc
    rw [Real.coe_toNNReal _ hx₀.le] at hg
    have htime : 0 < deriv (flowTime L) x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxc]
      exact mul_pos hg (chiReal_pos hxc)
    have ht' := (differentiableAt_of_deriv_ne_zero htime.ne').hasDerivAt
    obtain ⟨hp, he⟩ := phi_time_derivative_rayleigh hL (β := x.toNNReal) hxc k
    unfold timeDeriv at he
    rw [Real.coe_toNNReal _ hx₀.le] at hp he
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)] at he
    have hle : deriv f x ≤ (f x + m) * deriv (flowTime L) x :=
      (div_le_iff₀ htime).mp (he.le.trans (hf _ hx'))
    have hD : HasDerivAt F
        (w x * -deriv (flowTime L) x * (f x + m) + w x * deriv f x) x :=
      (ht'.const_sub (flowTime L s)).exp.mul
        ((hp.differentiableAt (Ici_mem_nhds hx₀)).hasDerivAt.add_const m)
    refine ⟨hD.differentiableAt, hD.deriv.trans_le ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ w x from (Real.exp_pos _).le)]
  have ha : AntitoneOn F (Set.Icc (s : ℝ) t) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).2)
  intro b hb
  have hab : (b : ℝ) ∈ Set.Icc (s : ℝ) t := ⟨hb.1, hb.2⟩
  have hw : w b ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (Auxiliary269.time_mono hb.1
    (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hb.2).trans_lt ht)).ne))
  have hp : 0 ≤ f b := by
    simpa [f] using (phi_bounds hL ((ENNReal.coe_le_coe.mpr hb.2).trans_lt ht) k).1
  have hb' : F b ≤ f b + m := mul_le_of_le_one_left (by positivity) hw
  have ht' : 2 * m ≤ F t := by
    rw [neg_sub] at hlo
    simpa only [F, w, f, Real.toNNReal_coe] using
      hlo.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm.le) (Real.exp_pos _).le)
  have hle := ht'.trans ((ha hab (Set.right_mem_Icc.mpr (hab.1.trans hab.2)) hab.2).trans hb')
  simp only [f, Real.toNNReal_coe] at hle
  linarith only [hle]

private theorem terminal_lower {d h A x φ : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hA : 0 < A)
    (hh : h = 1 / 72 * Real.log (1 / d)) (hx : 0 ≤ x) (hk : x ≤ 2 * d ^ (-(1 / 128 : ℝ)))
    (hsmall : A * d ^ (1 / 288 : ℝ) ≤ 1 / 200)
    (hp : (1 + x ^ 2 / 12)⁻¹ / A ≤ φ) :
    2 * d ^ (1 / 16 : ℝ) ≤ Real.exp (-h) * φ := by
  have he : Real.exp (-h) = d ^ (1 / 72 : ℝ) := by
    rw [hh, Real.rpow_def_of_pos hd, one_div d, Real.log_inv]
    congr 1
    ring
  have hx2 : x ^ 2 ≤ 4 * d ^ (-(1 / 64 : ℝ)) := by
    refine (pow_le_pow_left₀ hx hk 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le]
    norm_num
  have hq : 1 + x ^ 2 / 12 ≤ 2 * d ^ (-(1 / 64 : ℝ)) := by
    linarith only [hx2, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁
      (show -(1 / 64 : ℝ) ≤ 0 by norm_num)]
  have hl : d ^ (1 / 64 : ℝ) / 2 / A ≤ φ := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hA.le) hp
    refine le_trans ?_ (inv_anti₀ (by positivity) hq)
    rw [Real.rpow_neg hd.le, mul_inv_rev, inv_inv, div_eq_mul_inv]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_div_assoc, ← mul_div_assoc, ← Real.rpow_add hd, le_div_iff₀ hA]
  have hs : A * d ^ ((1 / 16 : ℝ) - (1 / 72 + 1 / 64)) ≤ 1 / 200 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num))
      hA.le).trans hsmall
  have hs' := mul_le_mul_of_nonneg_right hs
    (Real.rpow_pos_of_pos hd (1 / 72 + 1 / 64)).le
  rw [mul_assoc, ← Real.rpow_add hd, sub_add_cancel] at hs'
  linarith only [hs', Real.rpow_pos_of_pos hd (1 / 72 + 1 / 64)]

private theorem mass_small {D d db : ℝ} {m : ℝ≥0∞} (hD : 0 < D)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hdb : 0 < db) (hle : db ≤ 2 * d)
    (hs : D * d ^ (1 / 288 : ℝ) ≤ 1 / 200)
    (htiny : d ^ (1 / 1152 : ℝ) ≤ 1 / 48)
    (hm : m ≤ ENNReal.ofReal (D * db ^ (3 / 5 : ℝ))) :
    db ≤ d ^ (1 / 16 : ℝ) ∧ m.toReal ≤ d ^ (1 / 16 : ℝ) := by
  have hp : db ^ (3 / 5 : ℝ) ≤ 2 * d ^ (3 / 5 : ℝ) := by
    refine (Real.rpow_le_rpow hdb.le hle (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  constructor
  · have h : d ^ (1 - 1 / 16 : ℝ) ≤ 1 / 48 :=
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)).trans htiny
    have hh := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hd (1 / 16)).le
    rw [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one] at hh
    linarith only [hh, hd, hle]
  · have h : D * d ^ (3 / 5 - 1 / 16 : ℝ) ≤ 1 / 200 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num))
        hD.le).trans hs
    have hh := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hd (1 / 16)).le
    rw [mul_assoc, ← Real.rpow_add hd, sub_add_cancel] at hh
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith only [hh, mul_le_mul_of_nonneg_left hp hD.le, Real.rpow_pos_of_pos hd (1 / 16)]

private theorem transport_rate {c d C D F h : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hh : h = 1 / 72 * Real.log (1 / d))
    (hF : Real.sqrt (C + C * (Real.sqrt (1 / c ^ 3) + D) + C * (8 * D)) ≤ F) :
    C * Real.exp (-h / 2) + C * Real.exp (4 * h) *
      (Real.sqrt (1 / c ^ 3) * d ^ (1 / 16 : ℝ) + D * d ^ (1 / 8 : ℝ)) +
      C / d ^ (1 / 16 : ℝ) * (8 * D * d ^ (1 / 8 : ℝ)) ≤
        (F * d ^ (1 / 288 : ℝ)) ^ 2 := by
  have he : Real.exp (4 * h) * d ^ (1 / 16 : ℝ) = d ^ (1 / 144 : ℝ) := by
    rw [hh, Real.rpow_def_of_pos hd, Real.rpow_def_of_pos hd, ← Real.exp_add,
      one_div d, Real.log_inv]
    congr 1
    ring
  have he' : Real.exp (-h / 2) = d ^ (1 / 144 : ℝ) := by
    rw [hh, Auxiliary435.discount_eq hd]
  have hmid : C * Real.exp (4 * h) *
      (Real.sqrt (1 / c ^ 3) * d ^ (1 / 16 : ℝ) + D * d ^ (1 / 8 : ℝ)) ≤
      C * (Real.sqrt (1 / c ^ 3) + D) * d ^ (1 / 144 : ℝ) := by
    rw [← he]
    have hpow : d ^ (1 / 8 : ℝ) ≤ d ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
    refine (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hD.le))
      (show 0 ≤ C * Real.exp (4 * h) by positivity)).trans_eq ?_
    ring
  have hend : C / d ^ (1 / 16 : ℝ) * (8 * D * d ^ (1 / 8 : ℝ)) ≤
      C * (8 * D) * d ^ (1 / 144 : ℝ) := by
    have h : d ^ (1 / 8 : ℝ) = d ^ (1 / 16 : ℝ) * d ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hd]; norm_num
    rw [h]
    refine le_trans (b := C * (8 * D) * d ^ (1 / 16 : ℝ)) (le_of_eq (by field_simp)) ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num))
      (by positivity)
  have hf := pow_le_pow_left₀ (by positivity) hF 2
  rw [Real.sq_sqrt (by positivity)] at hf
  rw [he', mul_pow F, ← Real.rpow_mul_natCast hd.le,
    show (1 / 288 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 / 144 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add le_rfl hmid) hend

private theorem parallel_rate {d D F : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hD : 0 < D)
    (hF : 1 + D ≤ F) :
    (d + D * d ^ (3 / 5 : ℝ)) / d ^ (1 / 16 : ℝ) ≤ F * d ^ (1 / 288 : ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_assoc, ← Real.rpow_add hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hF (by positivity))
  rw [add_mul, one_mul]
  apply add_le_add
  · exact (Real.rpow_one d).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) hD.le

private theorem scalar_rates {d R B E F : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hR : 1 ≤ R) (hRd : R ≤ 4 * d ^ (-(1 / 128 : ℝ)))
    (hB : 0 < B) (hE : 0 < E) (hb : 256 * B ≤ F) (he : 16384 * E ≤ F) :
    B * R ^ 4 * Real.sqrt d ≤ F * d ^ (1 / 288 : ℝ) ∧
    E * R ^ 4 * d * Real.log (1 / d) ≤ F * d ^ (1 / 288 : ℝ) := by
  obtain ⟨-, hi, ha⟩ := Auxiliary460.pow_bounds hd hd₁ hR hRd
  have hq : d ^ (1 / 4 : ℝ) ≤ d ^ (1 / 288 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hf : 0 ≤ F := le_trans (by positivity) hb
  constructor
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi hB.le).trans ?_
    rw [← mul_assoc, mul_comm B]
    exact mul_le_mul hb hq (by positivity) hf
  · rw [mul_assoc E, mul_assoc E]
    refine (mul_le_mul_of_nonneg_left ha hE.le).trans ?_
    rw [← mul_assoc, mul_comm E]
    exact mul_le_mul he hq (by positivity) hf

private theorem variance_le {L : ℕ} {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {b : ℝ≥0}
    (hbc : (b : ℝ≥0∞) < criticalIntensity L)
    (hlo : entryS0 L / 2 ≤ flowTime L b) (hbT : flowTime L b ≤ T)
    (k : UnitAddTorus (Fin 6)) :
    markVariance L b k ≤ ENNReal.ofReal (flowLambda L b) := by
  have hv := (H.1.2.2.2 b b.coe_nonneg (by simpa using hbc) hlo hbT).2.2.2.1
  rw [Real.toNNReal_coe] at hv
  exact (le_iSup (markVariance L b) k).trans ((le_add_self).trans hv)

end Auxiliary1193

open Auxiliary1193

end Z6

end
