module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Evolution.StoppedVolumeMomentFinalInductionAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedRefinedPairVolumeMomentBoundAux
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Defs.Sec5
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.FutureVolumeExteriorFormula

import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureVolumeSprinkling
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureWiredSeedTupleDomination
import Z6.Evolution.FutureFourierMarkTransportAux

/-!
# Stopped low normalized volume moments

The pure pair terms are bounded by conditioning at the earlier end of the stopped window and
comparing the two growing clusters with independent wired seeds. The mixed terms are controlled by
the second attachment rate. Differential comparison then bounds orders three through six.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary2967

namespace Auxiliary2967

open Auxiliary2965 (rate size)
open Auxiliary59 (pairScore)

private noncomputable abbrev rawSeed (L : ℕ) (s t : ℝ≥0) (i : ℕ) (A : Finset Auxiliary74.Site) := ∫⁻ q, size (Auxiliary52.later A q)^(i+1) ∂Auxiliary52.seedLaw L s t

private theorem seed_card_factor {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t) (i : ℕ) {A : Finset Auxiliary74.Site} (hA : A.Nonempty) :
    (A.card:ℝ≥0∞)*Auxiliary73.seedU L s t i A = ENNReal.ofReal (chiReal L s/(chiReal L t*zetaReal L t^i))*rawSeed L s t i A := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχ := chi_pos_at ht
  have hζ := zero_lt_one.trans_le (zeta_one_at ht)
  have hA' : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hc : susceptibility L s / (susceptibility L t * (A.card:ℝ≥0∞) * ENNReal.ofReal (zetaReal L t)^i) =
      ENNReal.ofReal (chiReal L s / (chiReal L t * A.card * zetaReal L t^i)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hχ.le,
      ENNReal.ofReal_natCast,ENNReal.ofReal_pow hζ.le,chiReal_coe,chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hs).ne,ENNReal.ofReal_toReal (susceptibility_lt_top ht).ne]
  dsimp only [Auxiliary73.seedU]
  rw [hc,← mul_assoc,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

private theorem pair_one_end {L i : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t) (hGs : 0 < flowG L s) (hGt : 0 < flowG L t)
    (hraw : ∀ A B : Finset Auxiliary74.Site, A.Nonempty → B.Nonempty → Disjoint A B →
      (∫⁻ q in {q | joined A B q ≠ joined B A q}, size (joined A B q)^(i+1)*size (joined B A q)
        ∂Auxiliary52.seedLaw L s t) ≤ rawSeed L s t i A * rawSeed L s t 0 B) :
    Auxiliary74.moment L t i 0 ≤ ENNReal.ofReal (flowG L s / flowG L t) *
      Auxiliary60.pairEval L s (Auxiliary60.pairLift fun A B => Auxiliary73.seedU L s t i A * Auxiliary73.seedU L s t 0 B) := by
  classical
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχs := chi_pos_at hs
  have hχt := chi_pos_at ht
  have hζ := zero_lt_one.trans_le (zeta_one_at ht)
  let r := (chiReal L t/chiReal L s)^2
  let R := ENNReal.ofReal r
  let U := Auxiliary73.seedU L s t
  let f := fun (A _ : Set Auxiliary74.Site) => Auxiliary74.weight L t i A
  let g := Auxiliary60.pairLift fun A B => U i A * U 0 B
  have hf : Measurable (fun p : Set Auxiliary74.Site × Set Auxiliary74.Site => f p.1 p.2) :=
    ((Bridge.measurable_coe_encard.comp measurable_fst).ennreal_toReal.div_const _).ennreal_ofReal.pow_const i
  have hfac (A B : Set Auxiliary74.Site) : g A B = finLift (U i) A * finLift (U 0) B := by
    by_cases ha : A.Finite <;> by_cases hb : B.Finite <;> simp [g,finLift,ha,hb]
  have hg (x y : Auxiliary74.Site) : Measurable fun ω => g (cluster ω x) (cluster ω y) := by
    simp_rw [hfac]; exact ((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster x)).mul ((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster y))
  have hF (x y : Auxiliary74.Site) := hf.comp ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y))
  have hgInv (z : Auxiliary74.Site) (A B : Set Auxiliary74.Site) : g ((·+z) '' A) ((·+z) '' B) = g A B := by
    simp only [hfac,Auxiliary60.lift_shift (U _) (Auxiliary73.seedU_shift L s t _)]
  have hscore (x y : Auxiliary74.Site) := Auxiliary59.measurable_pairScore.comp ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y))
  have hedge (y : Auxiliary74.Site) : (∫⁻ ω, pairScore (cluster ω 0) (cluster ω y)*f (cluster ω 0) (cluster ω y) ∂percolationMeasure L t) ≤
      R * ∫⁻ ω, pairScore (cluster ω 0) (cluster ω y)*g (cluster ω 0) (cluster ω y) ∂percolationMeasure L s := by
    rw [← lintegral_const_mul' R _ ENNReal.ofReal_ne_top]
    apply vertex_comparison hst ht 0 y (fun A B => pairScore A B*f A B) (fun A B => R*(pairScore A B*g A B))
      (Auxiliary59.measurable_pairScore.mul hf) (((hscore 0 y).mul (hg 0 y)).const_mul R) (by simp [Auxiliary59.pairScore])
    intro A B hA hB hd
    have hne : (A:Set Auxiliary74.Site) ≠ B := fun h => (Finset.disjoint_left.mp hd) hA.choose_spec (Finset.coe_inj.mp h ▸ hA.choose_spec)
    let Z := ENNReal.ofReal (1/zetaReal L t^i)
    have hcoef : R*(pairScore A B*g A B) = Z*(rawSeed L s t i A*rawSeed L s t 0 B) := by
      simp only [Auxiliary59.pairScore,hne,ite_false,hfac,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
      rw [show (A.card:ℝ≥0∞)*B.card*(U i A*U 0 B) = (A.card*U i A)*(B.card*U 0 B) by ac_rfl,
        seed_card_factor hst ht i hA,seed_card_factor hst ht 0 hB]
      simp only [pow_zero,mul_one]
      rw [show ∀ a b c d : ℝ≥0∞, R*(a*b*(c*d)) = (R*a*c)*(b*d) from fun _ _ _ _ => by ac_rfl]
      congr 1
      dsimp only [R,r,Z]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hcoef]
    apply le_trans _ (mul_le_mul_right (hraw A B hA hB hd) Z)
    have hmD : MeasurableSet {q | joined A B q ≠ joined B A q} := Auxiliary59.measurable_distinct A B
    rw [← lintegral_indicator hmD, ← lintegral_const_mul' Z _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    by_cases he : joined A B q = joined B A q
    · simp [Auxiliary59.pairScore,he,Set.indicator,joined]
    dsimp only
    rw [Set.indicator_of_mem (show q ∈ {q | joined A B q ≠ joined B A q} from he)]
    simp only [Auxiliary59.pairScore,he,ite_false,f,Auxiliary74.weight,normalizedVolume,ENNReal.ofReal_div_of_pos hζ]
    have hpow := pow_le_pow_left' (show ENNReal.ofReal (size (joined A B q)).toReal ≤ size (joined A B q) from ENNReal.ofReal_toReal_le) i
    rw [div_eq_mul_inv,mul_pow,← ENNReal.inv_pow]
    apply (mul_le_mul_right (mul_le_mul_left hpow _) _).trans_eq
    simp only [Z,ENNReal.ofReal_div_of_pos (pow_pos hζ _),ENNReal.ofReal_one,ENNReal.ofReal_pow hζ.le, pow_succ,div_eq_mul_inv,one_mul,size]
    ac_rfl
  have heval : Auxiliary74.moment L t i 0 = Auxiliary60.pairEval L t f := by simp [Auxiliary74.moment,Auxiliary60.pairEval,Auxiliary74.weight,f]
  rw [heval, contact_sum ht f hF (by intro z A B; simp only [f,Auxiliary74.weight,normalizedVolume,(add_left_injective z).encard_image]),
    contact_sum hs g hg hgInv]
  have hnum := tsum_le_tsum fun y => mul_le_mul_right (hedge y) (rate L 0 y)
  simp_rw [mul_left_comm (rate L 0 _) R] at hnum
  rw [ENNReal.tsum_mul_left] at hnum
  apply (ENNReal.div_le_div_right hnum _).trans_eq
  simp only [div_eq_mul_inv]
  rw [show ∀ n a : ℝ≥0∞, R*n*a= (R*a)*n from fun _ _ => by ac_rfl]
  rw [mul_left_comm _ _ (_ : ℝ≥0∞)⁻¹,mul_comm _ (∑' _ : Auxiliary74.Site, _)]
  congr 1
  change ENNReal.ofReal r/ENNReal.ofReal (flowG L t*chiReal L t^2) = ENNReal.ofReal (flowG L s/flowG L t)/ENNReal.ofReal (flowG L s*chiReal L s^2)
  rw [← ENNReal.ofReal_div_of_pos (by positivity),← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; dsimp only [r]; field_simp

private theorem vb_card {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) : volumeBiased L b (fun A => (A.encard : ℝ≥0∞)) = ENNReal.ofReal (zetaReal L b) := by
  rw [volumeBiased]
  simp_rw [← sq]
  change volumeMoment L b 2 / susceptibility L b = _
  rw [zetaReal, ENNReal.ofReal_div_of_pos (chiReal_pos (by simpa using hb)), chiReal_coe, Real.toNNReal_coe, volumeMoment_two,
    ENNReal.ofReal_toReal (show volumeSecondMoment L b ≠ ⊤ by simpa only [volumeMoment_two] using (volumeMoment_lt_top hb 2).ne),
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

private theorem chi_increment {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c) (hc : Auxiliary71.Sub L c) (hG : ∀ a ∈ Icc b c, 0 < flowG L a ∧ flowG L a ≤ flowG L b) :
    chiReal L c - chiReal L b ≤ ((c:ℝ)-b)*flowG L b*chiReal L c^2 := by
  let D x := flowG L x * chiReal L x ^ 2
  have hp (x : ℝ) (hx : x ∈ Icc (b:ℝ) c) : HasDerivWithinAt (chiReal L) (D x) (Icc (b:ℝ) c) x ∧ 0 < flowG L x ∧ flowG L x ≤ flowG L b := by
    have hx₀ := b.coe_nonneg.trans hx.1
    have hx' : x.toNNReal ∈ Icc b c := ⟨by simpa [← NNReal.coe_le_coe, Real.coe_toNNReal x hx₀] using hx.1, Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
    have hg := hG x.toNNReal hx'
    rw [Real.coe_toNNReal _ hx₀] at hg
    have hχ := chiReal_pos ((ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hc : ENNReal.ofReal (c:ℝ) < criticalIntensity L))
    exact ⟨(chi_deriv_of_pos hg.1 hχ).mono (fun _ hy => b.coe_nonneg.trans hy.1),hg⟩
  have hB (x : ℝ) (hx : x ∈ Ico (b:ℝ) c) : ‖D x‖ ≤ flowG L b * chiReal L c^2 := by
    have hg := (hp x ⟨hx.1,hx.2.le⟩).2
    have hχ : chiReal L x ≤ chiReal L c := by
      simpa only [chiReal,Real.toNNReal_coe] using ENNReal.toReal_mono (susceptibility_lt_top hc).ne
        (susceptibility_mono L (Real.toNNReal_le_iff_le_coe.mpr hx.2.le))
    dsimp [D]
    rw [abs_of_nonneg (mul_nonneg hg.1.le (sq_nonneg _))]
    exact mul_le_mul hg.2 (pow_le_pow_left₀ ENNReal.toReal_nonneg hχ 2) (sq_nonneg _) (hg.1.trans_le hg.2).le
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hp x hx).1) hB (c:ℝ) (show (c:ℝ) ∈ Icc (b:ℝ) c from ⟨hbc,le_rfl⟩)
  rw [Real.norm_eq_abs] at h
  linarith only [h, le_abs_self (chiReal L c-chiReal L b)]

/-- A one-step bound for the mean seed-density shortfall. -/
private theorem shortfall_step {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c) (hc : Auxiliary71.Sub L c)
    (hG : ∀ a ∈ Icc b c, 0 < flowG L a ∧ flowG L a ≤ flowG L b) (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    {ε : ℝ} (hε : 0 < ε) (he : eta1 L b ≤ ENNReal.ofReal ε ^ 2) :
    let q := chiReal L b / chiReal L c
    let r := 1-q
    let x := (c:ℝ)-b
    seedShortfall L b c ≤ ENNReal.ofReal (r*(2*r+x*zetaReal L b+2*ε)) := by
  intro q r x
  have hb := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have hb' : ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb
  have hc' : ENNReal.ofReal (c:ℝ) < criticalIntensity L := by simpa using hc
  have hχ := chiReal_pos hc'
  have hq : 0 ≤ q := (div_pos (chiReal_pos hb') hχ).le
  have hq₁ : q ≤ 1 := (div_le_one hχ).mpr (chi_mono_at hbc hc)
  have hr : 0 ≤ r := sub_nonneg.mpr hq₁
  have hx : 0 ≤ x := sub_nonneg.mpr hbc
  have hgb := (hG b ⟨le_rfl,hbc⟩).1
  let α := q*x*(flowG L b*chiReal L b)
  have hα : r*q^2 ≤ α := by
    have hd := chi_increment hbc hc hG
    have heq : r*q^2 = (chiReal L c-chiReal L b) * q^2 / chiReal L c := by dsimp [r,q]; field_simp
    rw [heq]
    apply (div_le_iff₀ hχ).mpr
    calc _ ≤ (((c:ℝ)-b)*flowG L b*chiReal L c^2)*q^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
         _ = _ := by dsimp [q,x,α]; field_simp
  let V := finLift (fun A => ENNReal.ofReal ((attachRate L b 1 A-1)^2))
  let gain := fun C : Set Auxiliary74.Site => (ENNReal.ofReal (2*r+ε) * (1:ℝ≥0∞) + ENNReal.ofReal x * (C.encard : ℝ≥0∞)) + ENNReal.ofReal ε⁻¹ * V C
  have hg₂ : volumeBiased L b V = eta1 L b := by rw [eta1,hmean]
  have hnon : 0 ≤ 2*r+ε := by positivity
  have hstep := vb_linear_bound hb (fun C => 1-seedDensity L b c C) gain gain (ENNReal.ofReal r) 0 ENNReal.ofReal_ne_top (by simp) (fun A hA => by
    simp only [zero_mul,add_zero,seedDensity,finLift_coe,Auxiliary52.posOp_one L b c hA]
    obtain ⟨_, hfin, _⟩ := Auxiliary57.scalar_exterior_formula hL hbc hc A hA
    have hcard : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
    have hm := seed_step_lower hL hbc hc A hA
    have hD : q + α/(1+x*A.card)*attachRate L b 1 A ≤ (seedSpatialMoment L b c 0 A).toReal := by
      change q + q / A.card * (x / (1+x*A.card) * (attachMoment L b A 1).toReal) ≤ _ at hm
      rw [show α/(1+x*A.card)*attachRate L b 1 A = q/A.card*(x/(1+x*A.card)*(attachMoment L b A 1).toReal) by
        dsimp only [α,attachRate]
        rw [volumeMoment_one,← chiReal_coe]
        field_simp [ne_of_gt (chiReal_pos hb')]]
      exact hm
    have hrate : 0 ≤ attachRate L b 1 A := by dsimp [attachRate]; positivity [chiReal_pos hb']
    have hi := defect_scalar hq hq₁ (rfl : r=1-q) hx (Nat.cast_nonneg A.card) hrate hε hα hD
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    apply (ENNReal.ofReal_le_ofReal hi).trans_eq
    dsimp only [gain,V]
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.ofReal_mul hr, show 2*r+x*A.card+ε+(attachRate L b 1 A-1)^2/ε =
      ((2*r+ε)+x*A.card)+ε⁻¹*(attachRate L b 1 A-1)^2 by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hnon (by positivity),
      ENNReal.ofReal_mul hx, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), ENNReal.ofReal_natCast,mul_one])
  simp only [zero_mul,add_zero] at hstep
  apply hstep.trans
  have hζ := (one_le_zetaReal hb').trans' zero_le_one
  have hconst (a : ℝ≥0∞) : volumeBiased L b (fun _ => a) = a := by simpa only [mul_one, vb_one hb] using volumeBiased_const_mul hb a (fun _ => 1)
  have hvar : ENNReal.ofReal ε⁻¹ * eta1 L b ≤ ENNReal.ofReal ε := by
    apply (mul_le_mul_right he _).trans_eq
    rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
    congr 1
    field_simp
  have hgain : volumeBiased L b gain ≤ ENNReal.ofReal (2*r+x*zetaReal L b+2*ε) := by
    dsimp only [gain]
    simp only [mul_one,vb_add hb,volumeBiased_const_mul hb,vb_card hb,hg₂,hconst]
    calc _ ≤ (ENNReal.ofReal (2*r+ε)+ENNReal.ofReal x * ENNReal.ofReal (zetaReal L b))+ENNReal.ofReal ε := add_le_add_right hvar _
         _ = _ := by rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add hnon (mul_nonneg hx hζ),
                           ← ENNReal.ofReal_add (by positivity) hε.le]; congr 1; ring
  simpa only [ENNReal.ofReal_mul hr] using mul_le_mul_right hgain (ENNReal.ofReal r)

private theorem window_shortfall {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U) (hg : AntitoneOn (fun u : ℝ≥0 => flowG L u) (Icc s t))
    (hdata : ∀ b ∈ Icc s t, 0 < flowG L b ∧ flowG L b * chiReal L t ≤ U ∧ zetaReal L b ≤ U ∧
      volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 ∧ eta1 L b ≤ ENNReal.ofReal ε ^ 2) :
    seedShortfall L s t ≤ ENNReal.ofReal (3*ε*(flowTime L t-flowTime L s)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 3*((t:ℝ)-s)*U/ε)
  have hx₀ : 0 ≤ (t:ℝ)-s := sub_nonneg.mpr hst
  have hN₀ : 0 < (N:ℝ) := by linarith [show 0 ≤ 3*((t:ℝ)-s)*U/ε by positivity]
  let a (j : ℕ) : ℝ≥0 := ⟨s + ((t:ℝ)-s)*j/N, by positivity⟩
  have ha (j : ℕ) : (a j : ℝ) = s + ((t:ℝ)-s)*j/N := rfl
  have hzero : a 0 = s := by apply NNReal.eq; rw [ha]; simp
  have hlast : a N = t := by apply NNReal.eq; rw [ha]; field_simp; ring
  have hmono : Monotone a := by intro i j hij; rw [← NNReal.coe_le_coe,ha,ha]; gcongr
  have mem (j : ℕ) (hj : j ≤ N) : a j ∈ Icc s t := ⟨hzero ▸ hmono (Nat.zero_le j), hlast ▸ hmono hj⟩
  have hs : Auxiliary71.Sub L s := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hrange (j : ℕ) (hj : j ≤ N) : seedShortfall L s (a j) ≤ ENNReal.ofReal (3*ε*(flowTime L (a j)-flowTime L s)) := by
    induction j with
    | zero =>
      rw [hzero]
      have hz := shortfall_step hL (b := s) le_rfl hs (fun b hb => by
        rw [le_antisymm hb.2 hb.1]
        exact ⟨(hdata s ⟨le_rfl,hst⟩).1,le_rfl⟩)
        (hdata s ⟨le_rfl,hst⟩).2.2.2.1 hε (hdata s ⟨le_rfl,hst⟩).2.2.2.2
      simpa [div_self (chi_pos_at hs).ne'] using hz
    | succ j ih =>
      let b := a j
      let c := a (j+1)
      have hb := mem j (by omega)
      have hc := mem (j+1) hj
      have hbc : b ≤ c := hmono (Nat.le_succ _)
      have hcrit := (ENNReal.coe_le_coe.mpr hc.2).trans_lt ht
      have hbcrit := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
      have htχ : 0 < chiReal L c := chi_pos_at hcrit
      have hbχ : 0 < chiReal L b := chi_pos_at hbcrit
      have hgc : ∀ v ∈ Icc b c, 0 < flowG L v ∧ flowG L v ≤ flowG L b := fun v hv =>
        let hv' : v ∈ Icc s t := ⟨hb.1.trans hv.1,hv.2.trans hc.2⟩
        ⟨(hdata v hv').1,hg hb hv' hv.1⟩
      let r := 1-chiReal L b/chiReal L c
      let x := (c:ℝ)-b
      have hx : 0 ≤ x := sub_nonneg.mpr hbc
      have dx : x = ((t:ℝ)-s)/N := by dsimp only [x,b,c]; rw [ha,ha,Nat.cast_add,Nat.cast_one]; ring
      have hstep := shortfall_step hL hbc hcrit hgc (hdata b hb).2.2.2.1 hε (hdata b hb).2.2.2.2
      change seedShortfall L b c ≤ ENNReal.ofReal (r*(2*r+x*zetaReal L b+2*ε)) at hstep
      have hχle : chiReal L c ≤ chiReal L t := chi_mono_at hc.2 ht
      have hr : r ≤ x*U := by
        have hd := chi_increment hbc hcrit hgc
        have heq : r = (chiReal L c-chiReal L b)/chiReal L c := by rw [sub_div, div_self htχ.ne']
        rw [heq, div_le_iff₀ htχ]
        apply hd.trans
        have hprod := (mul_le_mul_of_nonneg_left hχle (hdata b hb).1.le).trans (hdata b hb).2.1
        calc _ = (x*(flowG L b*chiReal L c))*chiReal L c := by ring
             _ ≤ _ := by gcongr
      have hsmall : 3*(x*U) ≤ ε := by
        rw [dx, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hN₀]
        have hh : 3*((t:ℝ)-s)*U/ε ≤ N := by linarith
        linarith [(div_le_iff₀ hε).mp hh]
      have hrtime : r ≤ flowTime L c-flowTime L b := by
        simpa only [r,inv_div,Real.log_div htχ.ne' hbχ.ne',flowTime] using Real.one_sub_inv_le_log_of_pos (div_pos htχ hbχ)
      have ht₁ := Auxiliary71.time_mono hb.1 (susceptibility_lt_top hbcrit).ne
      have ht₂ := Auxiliary71.time_mono hbc (susceptibility_lt_top hcrit).ne
      apply (shortfall_triangle hb.1 hbc hcrit).trans
      apply (add_le_add (ih (by omega)) hstep).trans
      apply (add_le_add_right (ENNReal.ofReal_le_ofReal (show r*(2*r+x*zetaReal L b+2*ε) ≤ 3*ε*(flowTime L c-flowTime L b) by
          have hh := mul_le_mul_of_nonneg_left (hdata b hb).2.2.1 hx
          calc _ ≤ (flowTime L c-flowTime L b)*(2*r+x*zetaReal L b+2*ε) := mul_le_mul_of_nonneg_right hrtime (by
                  have : 0 ≤ r := sub_nonneg.mpr ((div_le_one htχ).mpr (chi_mono_at hbc hcrit))
                  have hz := zeta_one_at hbcrit
                  positivity)
               _ ≤ (flowTime L c-flowTime L b)*(3*ε) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht₂)
               _ = _ := mul_comm _ _)) _).trans_eq
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (sub_nonneg.mpr ht₁)) (mul_nonneg (by positivity) (sub_nonneg.mpr ht₂))]
      congr 1
      change 3*ε*(flowTime L b-flowTime L s)+3*ε*(flowTime L c-flowTime L b)=_
      ring
  simpa only [hlast] using hrange N le_rfl

private theorem shortfall_of_eta {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {ε : ℝ} (hε : 0 < ε) (mono : AntitoneOn (fun a : ℝ≥0 => flowG L a) (Icc s t))
    (av : ∀ a : ℝ≥0, Auxiliary71.Sub L a → volumeBiasedReal L a (finLift (attachRate L a 1)) = 1) (et : ∀ a ∈ Icc s t, eta1 L a ≤ ENNReal.ofReal (ε^2)) :
    seedShortfall L s t ≤ ENNReal.ofReal (3*ε*(flowTime L t-flowTime L s)) := by
  apply window_shortfall hL hst ht hε (U := 1+chiReal L t+chiReal L t^2) (by
    have := chi_pos_at ht
    positivity) mono
  intro a ha
  have hc' := (ENNReal.coe_le_coe.mpr ha.2).trans_lt ht
  have ga := flow_bounds hL hc' (av a hc')
  have χt := chi_pos_at ht
  have χa := chi_pos_at hc'
  have hχat : chiReal L a ≤ chiReal L t := chi_mono_at ha.2 ht
  have hζ := (div_le_one (sq_pos_of_pos χa)).mp ga.2.2.2
  refine ⟨ga.1,by nlinarith [mul_le_mul_of_nonneg_right ga.2.1 χt.le], by nlinarith [pow_le_pow_left₀ χa.le hχat 2],av a hc',?_⟩
  rw [← ENNReal.ofReal_pow hε.le]; exact et a ha

private theorem weighted_excess {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c) (hc : Auxiliary71.Sub L c) (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    {M : ℝ} (hcap : ∀ A, A.Nonempty → seedSpatialMoment L b c 0 A ≤ ENNReal.ofReal M) :
    volumeBiased L b (fun C => ENNReal.ofReal (finLift (attachRate L b 1) C) *
      (seedDensity L b c C-1)) ≤ 2 * seedShortfall L b c + 2*ENNReal.ofReal M * eta1 L b := by
  have hb := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  let D := seedDensity L b c
  have hD : volumeBiased L b D = 1 := (Auxiliary52.pos_mean L hbc hc 1 (measurable_const (a := (1:ℝ≥0∞)))).trans (vb_one hc)
  have he : volumeBiased L b (fun C => D C-1) = seedShortfall L b c := by
    have hsum : (fun C => (D C-1)+1) = fun C => (1-D C)+D C := by
      funext C
      rcases le_total (D C) 1 with h | h
      · rw [tsub_eq_zero_of_le h,zero_add,tsub_add_cancel_of_le h]
      · rw [tsub_eq_zero_of_le h,zero_add,tsub_add_cancel_of_le h]
    have hh := congrArg (volumeBiased L b) hsum
    rw [vb_add hb,vb_add hb,vb_one hb,hD] at hh
    rw [add_comm _ 1,add_comm _ 1] at hh
    exact le_antisymm (ENNReal.cancel_of_ne (by simp) hh.le) (ENNReal.cancel_of_ne (by simp) hh.ge)
  let V := finLift fun A => ENNReal.ofReal ((attachRate L b 1 A-1)^2)
  have hV : volumeBiased L b V = eta1 L b := by rw [eta1,hmean]
  rw [← he,← hV]
  apply vb_linear_bound hb _ _ _ _ _ (by norm_num) (by finiteness)
  intro A hA
  simp only [V,D,seedDensity,finLift_coe,Auxiliary52.posOp_one L b c hA]
  let u := seedSpatialMoment L b c 0 A-1
  have hu : u ≤ ENNReal.ofReal M := tsub_le_self.trans (hcap A hA)
  by_cases hr : attachRate L b 1 A ≤ 2
  · have hr' : ENNReal.ofReal (attachRate L b 1 A) ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hr
    exact le_add_right (mul_le_mul_left hr' _)
  · have hr' : attachRate L b 1 A ≤ 2*(attachRate L b 1 A-1)^2 := by nlinarith [sq_nonneg (attachRate L b 1 A - 2)]
    have h₁ := ENNReal.ofReal_le_ofReal hr'
    rw [ENNReal.ofReal_mul (by norm_num)] at h₁
    norm_num only [ENNReal.ofReal_ofNat] at h₁
    apply le_add_left
    exact (mul_le_mul' h₁ hu).trans_eq (by ac_rfl)

open Auxiliary60 (pairEval pairLift)
private theorem one_end {L i : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t) (mean : volumeBiasedReal L s (finLift (attachRate L s 1)) = 1)
    (left : ∀ f : Set Auxiliary74.Site → ℝ≥0∞, pairEval L s (fun A _ => f A) = volumeBiased L s (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A)*f A))
    (right : ∀ f : Set Auxiliary74.Site → ℝ≥0∞, (∀ z : Auxiliary74.Site, ∀ A, f ((·+z) '' A) = f A) → pairEval L s (fun _ B => f B) =
      volumeBiased L s (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A)*f A))
    {ε H q M C R : ℝ} (hε : 0 ≤ ε) (hH : 0 ≤ H) (hq : 0 ≤ q) (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hη : eta1 L s ≤ ENNReal.ofReal (ε^2)) (hE : seedShortfall L s t ≤ ENNReal.ofReal H)
    (hD : ∀ A, A.Nonempty → seedSpatialMoment L s t 0 A ≤ ENNReal.ofReal M) (rem : Finset Auxiliary74.Site → ℝ≥0∞)
    (hU : ∀ A, A.Nonempty → Auxiliary73.seedU L s t i A ≤ ENNReal.ofReal (C*Auxiliary74.z L t (i+1))+rem A)
    (hrem : pairEval L s (pairLift (fun A B => rem A * Auxiliary73.seedU L s t 0 B)) ≤ ENNReal.ofReal R) (hpair : Auxiliary74.moment L t i 0 ≤ ENNReal.ofReal q *
      pairEval L s (pairLift (fun A B => Auxiliary73.seedU L s t i A * Auxiliary73.seedU L s t 0 B)))
    (hsmall : C*(ε + 2*H + 2*M*ε^2) ≤ 1/64) (hq' : q ≤ 1+1/64) : (Auxiliary74.moment L t i 0).toReal ≤ (1+1/16)*Auxiliary74.z L t (i+1)+2*R := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  let z := Auxiliary74.z L t (i+1)
  have hz : 0 ≤ z := Auxiliary74.z_nonneg ht _
  let cap := C*z
  have hcap : 0 ≤ cap := mul_nonneg hC hz
  let U := Auxiliary73.seedU L s t
  have hrate := Auxiliary73.rate_norm hs mean (sq_nonneg ε) hη
  rw [Real.sqrt_sq hε] at hrate
  have hleft := (Auxiliary69.cap_left_le L s (fun A => min (U i A) (ENNReal.ofReal cap))).trans ((left _).le.trans (Auxiliary69.capped_marginal hs (U i) _ _ hrate))
  have hmu : volumeBiased L s (finLift (U i)) = ENNReal.ofReal z := by simpa only [z,Auxiliary74.z,Nat.add_sub_cancel] using Auxiliary73.seedU_mean hst ht i
  rw [hmu] at hleft
  let f (A : Finset Auxiliary74.Site) := seedSpatialMoment L s t 0 A-1
  have hinv := Auxiliary60.lift_shift f (fun k A => congrArg (fun v : ℝ≥0∞ => v-1) (Auxiliary60.moment_shift L s t k A))
  have hw := weighted_excess hst ht mean hD
  have he := Auxiliary69.excess_right_le L s (fun A => U 0 A-1) f (fun A hA =>
    congrArg (fun v : ℝ≥0∞ => v-1) (Auxiliary73.seed_zero L s t A hA))
  rw [right _ hinv] at he
  have hcmp := vb_linear_bound hs (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A)*finLift f A)
    (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A)*(seedDensity L s t A-1)) (fun _ => 0)
    1 0 (by simp) (by simp) (fun A hA => by simp [seedDensity,finLift_coe,f,Auxiliary52.posOp_one L s t hA])
  simp only [one_mul,zero_mul,add_zero] at hcmp
  have he' := he.trans (hcmp.trans (hw.trans (add_le_add (mul_le_mul_right hE _) (mul_le_mul_right hη _))))
  have hp := (Auxiliary69.one_mark_estimate L s hs (U i) (U 0) rem (ENNReal.ofReal cap) ENNReal.ofReal_ne_top hU).trans
    (add_le_add (add_le_add hleft (mul_le_mul_right he' _)) hrem)
  have hf : Auxiliary74.moment L t i 0 ≤ ENNReal.ofReal (q*(z+ε*cap+cap*(2*H+2*M*ε^2)+R)) := by
    apply hpair.trans ((mul_le_mul_right hp _).trans_eq ?_)
    simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_ofNat]
  apply (ENNReal.toReal_le_of_le_ofReal (by positivity) hf).trans
  have hfactor : ε*cap+cap*(2*H+2*M*ε^2) ≤ (1/64)*z := by
    dsimp only [cap]
    linarith only [mul_le_mul_of_nonneg_right hsmall hz]
  have hq₂ : q*R ≤ 2*R := mul_le_mul_of_nonneg_right (by linarith) hR
  have hmain := mul_le_mul hq' (show z+ε*cap+cap*(2*H+2*M*ε^2) ≤ (1+1/64)*z by linarith) (by positivity) (by norm_num)
  change _ ≤ (1+1/16)*z+2*R
  linarith only [hmain,hq₂,hz]

private theorem tree_at {k L : ℕ} {β : ℝ≥0} (hk : 1 ≤ k) (hβlo : 1/2 ≤ (β:ℝ))
    (hβ : Auxiliary71.Sub L β) (hV : (β:ℝ)^2*flowG L β^2 ≤ flowV L β) (hG : 0 < flowG L β) :
    Auxiliary74.z L β k ≤ ((Nat.doubleFactorial (2*k-3):ℝ)+1)*4^(k-1)/flowG L β^(2*(k-1)) := by
  let D : ℝ := (Nat.doubleFactorial (2*k-3):ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsub : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hsub
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have htree := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne)) (volumeMoment_le_tree L β hk)
  have hm : (volumeMoment L β k).toReal ≤ D * chiReal L β ^ (2 * k - 1) := by
    simpa only [D, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, chiReal_coe] using htree
  have hβsq : (1 / 2 : ℝ) ^ 2 ≤ (β : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hβlo _
  have hscale : chiReal L β ^ 2 * flowG L β ^ 2 ≤ 4 * zetaReal L β := by
    unfold flowV at hV
    have hb := (le_div_iff₀ (sq_pos_of_pos hχ)).mp hV
    have hlo := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβsq (sq_nonneg (flowG L β))) (sq_nonneg (chiReal L β))
    nlinarith only [hlo, hb]
  apply (div_le_div_iff₀ (mul_pos hχ (pow_pos hζ _)) (pow_pos hG _)).mpr
  calc
    _ ≤ (D * chiReal L β ^ (2 * k - 1)) * flowG L β ^ (2 * (k - 1)) := mul_le_mul_of_nonneg_right hm (pow_nonneg hG.le _)
    _ = D * chiReal L β * (chiReal L β ^ 2 * flowG L β ^ 2) ^ (k - 1) := by
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, mul_pow, ← pow_mul, ← pow_mul]
      ring
    _ ≤ (D + 1) * chiReal L β * (4 * zetaReal L β) ^ (k - 1) := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow]; ring

end Auxiliary2967

set_option linter.unusedVariables false in

theorem stopped_low_normalized_volume_moments_of_inputs
    (h_normalized_volume_moment_evolution : ∀
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (hk : 1 ≤ k),
  let Site := Fin 6 → ℤ
  let z := fun (b : ℝ≥0) k =>
    (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
  let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  let moment := fun b i j =>
    E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i * (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
  (∀ i : ℕ, i ∈ Finset.Icc 1 k → moment β (i - 1) (k - i) < ⊤) ∧ DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) (β : ℝ) ∧
  timeDeriv L (fun b : ℝ => z b.toNNReal k) β + (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * z β k =
    (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment β (i - 1) (k - i)).toReal) / 2)
    (h_first_second_attach_rate_bounds : ∀
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
  ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧ 0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L → ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs → flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt → flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) → let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧ (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_marked_attachment_means : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k → rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) - ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal) ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) - ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) → rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1) (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_stopped_crude_volume_moment_induction : ∀ (n : ℕ) (Cp : ℝ) (hCp : 0 < Cp) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s → let Site := Fin 6 → ℤ
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i * (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        let G := flowG L βs
        (∀ k : ℕ, 3 ≤ k → k ≤ n → moment βt (k - 1) 0 < ⊤ ∧ moment βt 0 (k - 1) < ⊤ ∧
          ((k : ℝ) + 1) * ((moment βt 0 (k - 1)).toReal + (moment βt (k - 1) 0).toReal) / 2 = ((k : ℝ) + 1) * (moment βt (k - 1) 0).toReal ∧
          ((k : ℝ) - 2) / 2 ≤ 2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L βt - ((k : ℝ) + 1) * (1 + Cp * (1 + h) * Real.sqrt (d / G ^ 3))) ∧
        ∀ k : ℕ, 2 ≤ k → k ≤ n → z βt k ≤ C k / G ^ (k - 2))

    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 3 ≤ k → k ≤ 6 → z βt k ≤ C := by

  classical
  -- The mixed terms and the differential comparison reduce all four ranks to the pure marginal.
  suffices pure : ∃ Q > (0 : ℝ), ∃ n : ℕ, ∀ L ≥ n, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → ∀ b : ℝ≥0, Auxiliary71.Sub L b →
      entryS0 L ≤ flowTime L b → flowTime L b ≤ T → ∀ k : ℕ, 3 ≤ k → k ≤ 6 →
      Auxiliary74.z L b k ≤ Q ∨ (Auxiliary74.moment L b (k-1) 0).toReal ≤ (1+1/16)*Auxiliary74.z L b k + Q by
    obtain ⟨A, hA, np, hp⟩ := pure
    obtain ⟨c, hc, Ct, hCt, _, _, _, _, nw, hw⟩ := h_stopped_scale_window 0 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
    obtain ⟨ne, he⟩ := eventually_entry_large (1000*Ct)
    let B := (4096:ℝ)^4 * (32+4*c⁻¹^3)
    have hB : 0 < B := by dsimp [B]; positivity
    let bound := 1 + ∑ k ∈ Finset.range 7, |K' k| + 4*(7*A+768*B)
    have hsum : 0 ≤ ∑ k ∈ Finset.range 7, |K' k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbound : 0 < bound := by dsimp [bound]; linarith
    refine ⟨bound, hbound, max (max 1 nw) (max ne np), ?_⟩
    intro L hL T H t ht hs htT z k hk hk'
    have hL₁ : 1 ≤ L := by omega
    have win := hw L (by omega) T H
    have hev : Auxiliary71.Evolution L := ⟨fun b hb j hj => (h_normalized_volume_moment_evolution L hL₁ b hb j hj).1,
       fun b hb j hj => (h_normalized_volume_moment_evolution L hL₁ b hb j hj).2.1,
       fun b hb j hj => (h_normalized_volume_moment_evolution L hL₁ b hb j hj).2.2⟩
    obtain ⟨u, hut, hu⟩ := Auxiliary71.entry_exists hev ht hs
    have hu' : Auxiliary71.Sub L u := (ENNReal.coe_le_coe.mpr hut).trans_lt ht
    have hs₀ : 1000*Ct ≤ entryS0 L/2 := he L (by omega)
    have hhalf : entryS0 L / 2 ≤ entryS0 L := by linarith
    have hstart := entry_volume_moment_le H hu' (hhalf.trans hu.ge) hu.le k (by omega)
    have hKb : |K' k| ≤ ∑ j ∈ Finset.range 7, |K' j| := Finset.single_le_sum
      (f := fun j => |K' j|) (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    have hstart' : Auxiliary74.z L u k ≤ bound := by
      change Auxiliary74.z L u k ≤ K' k at hstart
      dsimp only [bound]
      linarith [le_abs_self (K' k)]
    have times (b : ℝ≥0) (hb : b ∈ Icc u t) : Auxiliary71.Sub L b ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T := by
      have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
      exact ⟨hbc, hu.ge.trans (Auxiliary71.time_mono hb.1 (susceptibility_lt_top hbc).ne), (Auxiliary71.time_mono hb.2 (susceptibility_lt_top ht).ne).trans htT⟩
    have scales (b : ℝ≥0) (hb : b ∈ Icc u t) : 0 < flowLambda L b ∧ flowLambda L b ≤ 1/1000 ∧ c*(flowLambda L b)^(0.287:ℝ) ≤ flowG L b := by
      obtain ⟨hbc, hpost, htop⟩ := times b hb
      obtain ⟨hb₀, _, htime, hgl, _⟩ := win.2.2 b hbc (hhalf.trans hpost) htop
      have hp₀ := flowLambda_pos hL₁ (by linarith : 0 < (b:ℝ)) (show ENNReal.ofReal (b:ℝ) < criticalIntensity L by simpa using hbc)
      have hh := (le_div_iff₀ hp₀).mp htime
      have hh' := mul_le_mul_of_nonneg_right (hs₀.trans (hhalf.trans hpost)) hp₀.le
      exact ⟨hp₀, by nlinarith only [hh, hh', hCt], hgl⟩
    have gpos (b : ℝ≥0) (hb : b ∈ Icc u t) : 0 < flowG L b := by
      obtain ⟨hpos,_,hgl⟩ := scales b hb
      exact (mul_pos hc (Real.rpow_pos_of_pos hpos _)).trans_le hgl
    apply fence ht hev (by omega : 1 ≤ k) hstart' gpos _ t ⟨hut, le_rfl⟩
    intro b hb heq
    obtain ⟨hbc,hpost,htop⟩ := times b hb
    obtain ⟨hpos,hdsmall,hgl⟩ := scales b hb
    have hgb := gpos b hb
    have hwin := win.2.1 b hbc hpost htop
    have hδ := H.1.2.1
    have hpv := (H.1.2.2.2 (b:ℝ) b.coe_nonneg (by simpa using hbc) (hhalf.trans hpost) htop).2.1
    have hvhi := (div_le_iff₀ hpos).mp (show vRate L b / flowLambda L b ≤ 0 by linarith [(abs_le.mp hpv).2])
    have hvlo : -(1/16) ≤ vRate L b := by
      have h := hwin.2.1
      linarith [neg_abs_le (vRate L b), abs_nonneg (gRate L b), abs_nonneg (uRate L b)]
    have hrate := h_first_second_attach_rate_bounds L hL₁ b hbc
    have hmean := h_marked_attachment_means L hL₁ b hbc
    have hmean₂ : volumeBiasedReal L b (finLift (attachRate L b 2)) ≤ 1 := by rw [hmean.2.1]; linarith
    have hvar₂ := eta2_le_lambda H hbc (hhalf.trans hpost) htop
    have hmix := mixed_forcing hL₁ hbc hgb (fun A hne => (hrate A hne).2) hmean₂ hvar₂
      (variance_scale hc hpos (by linarith) hgl) (1/4096) (by norm_num) (k-2) (by omega) (by omega)
    have hm : (Auxiliary74.moment L b (k-2) 1).toReal ≤ (1/4096)*Auxiliary74.z L b k + B := by
      rw [show k-2+2=k by omega] at hmix
      norm_num only [one_div, inv_inv] at hmix
      refine hmix.trans (add_le_add_right ?_ _)
      dsimp only [B]
      gcongr
      · norm_num
      · omega
    rcases hp L (by omega) T H b hbc hpost htop k hk hk' with hlow | hpure
    · change Auxiliary74.z L b k = bound at heq
      rw [heq] at hlow
      dsimp only [bound] at hlow
      linarith only [hlow,hsum,hA,hB]
    have hsl := low_slope hbc hev hA.le hB.le hk hk' hvlo hpure hm
    change Auxiliary74.z L b k = bound at heq
    rw [heq] at hsl
    dsimp only [bound] at hsl
    linarith only [hsl, hsum]
  have av (L : ℕ) (hL : 1 ≤ L) (b : ℝ≥0) (hb : Auxiliary71.Sub L b) := (h_marked_attachment_means L hL b hb).2.2
  have bij (L : ℕ) (hL : 1 ≤ L) := chi_bijection_from_mean hL (av L hL)
  have spr := future_volume_sprinkling_of_inputs bij (fun L hL b hb => flow_bounds hL hb (av L hL b hb))
  have cond := @cluster_conditioning_indep
  have extf := fun L hL s t hst ht A hA => @future_volume_exterior_formula_of_inputs cond bij L hL s t hst ht A hA
  have tuple := fun L hL s t hst ht => @future_wired_seed_tuple_domination_of_inputs cond extf spr L hL s t hst ht
  have seed := future_seed_volume_moment_bound_of_inputs extf spr h_stopped_scale_window (fun k hk δ₁ M₁ c₁ F F' hc₁ hc₁1 => by
      let D : ℝ := (Nat.doubleFactorial (2 * k - 3) : ℝ)
      have hD : 0 ≤ D := Nat.cast_nonneg _
      obtain ⟨c, hc, Ct, _, Cw, _, Ca, _, L₀, hwindow⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one δ₁ M₁ c₁ F F' hc₁ hc₁1
      refine ⟨(D + 1) * 4 ^ (k - 1), by positivity, max L₀ 1, ?_⟩
      intro L hL T hhist β hβ hstart hT
      obtain ⟨hβlo, _, _, hGlow, hV, _⟩ := (hwindow L ((le_max_left _ _).trans hL) T hhist).2.2 β hβ hstart hT
      have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
        rwa [ENNReal.ofReal_coe_nnreal]
      exact tree_at hk hβlo hβ hV ((mul_pos hc (Real.rpow_pos_of_pos
        (flowLambda_pos ((le_max_right _ _).trans hL) (by linarith : 0 < (β:ℝ)) hsub) _)).trans_le hGlow))
  have rem := future_seed_moment_remainder_pairs_of_inputs seed h_first_second_attach_rate_bounds
    h_moment_generator h_stopped_scale_window
  have hsds (i : Fin 6) := seed 6 i i.isLt δ M c₀ K K' hc₀ hc₀1
  choose Cs hCs Ls hLs using hsds
  let C (i : ℕ) := if hi : i < 6 then Cs ⟨i,hi⟩ else 1
  have hC (i : ℕ) (hi : i < 6) : 0 < C i := by simpa [C,hi] using hCs ⟨i,hi⟩
  let S := ∑ i : Fin 6, Cs i
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (hCs j).le
  obtain ⟨Cr,hCr,Lr,hr⟩ := rem 6 C hC δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cv,hCv,hv⟩ := spr (1/2) (by norm_num)
  obtain ⟨c,hc,Ct,hCt,Cw,hCw,_,_,Lw,hw⟩ := h_stopped_scale_window 70 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  let P := 1000*(1+Cw+S*(1+Cv))
  obtain ⟨D,hD,Ld,hd⟩ := h_stopped_crude_volume_moment_induction 6 P (by dsimp [P]; positivity)
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Le,he⟩ := eventually_entry_large (1000*Ct)
  let V := ∑ j ∈ Finset.range 7, D j
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ => (hD j).le
  refine ⟨1+16*V+2*Cr,by positivity, max (Finset.univ.sup Ls) (max 1 (max Lr (max Lw (max Ld Le)))),?_⟩
  intro L hL T H t ht post top k hk hk'
  have hL₁ : 1 ≤ L := by omega
  have W := hw L (by omega) T H
  have Wt := W.2.1 t ht post top
  obtain ⟨s,hst,half,stime⟩ := Wt.2.2.2.2
  let d := flowLambda L t
  let h := 70*Real.log (1/d)
  let G := flowG L s
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχ (a : ℝ≥0) (ha : a ≤ t) := susceptibility_lt_top ((ENNReal.coe_le_coe.mpr ha).trans_lt ht)
  have htime : flowTime L s = flowTime L t-h := stime
  have hs₀ := he L (by omega)
  have hhalf : entryS0 L/2 ≤ entryS0 L := by linarith
  obtain ⟨ht₀,_,htCt,_,_⟩ := W.2.2 t ht (hhalf.trans post) top
  have dpos : 0 < d := flowLambda_pos hL₁ (by linarith : 0 < (t:ℝ)) (by simpa using ht)
  have dsmall : d ≤ 1/1000 := by
    have hh := (le_div_iff₀ dpos).mp htCt
    have hh' := mul_le_mul_of_nonneg_right (hs₀.trans (hhalf.trans post)) dpos.le
    nlinarith only [hh,hh',hCt]
  have hcrud := hd L (by omega) T H t ht post top s (by norm_num at stime ⊢; exact stime)
  by_cases sPost : entryS0 L ≤ flowTime L s
  · right
    let ε := Real.sqrt (2*d)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε₂ : ε^2 = 2*d := Real.sq_sqrt (by positivity)
    have gg := flow_bounds hL₁ hs (av L hL₁ s hs)
    have gt := flow_bounds hL₁ ht (av L hL₁ t ht)
    have pt (a : ℝ≥0) (ha : a ∈ Icc s t) : Auxiliary71.Sub L a ∧ entryS0 L ≤ flowTime L a ∧ flowTime L a ≤ T :=
      ⟨(ENNReal.coe_le_coe.mpr ha.2).trans_lt ht,sPost.trans (Auxiliary71.time_mono ha.1 (hχ _ ha.2).ne),
        (Auxiliary71.time_mono ha.2 (susceptibility_lt_top ht).ne).trans top⟩
    have win (a : ℝ≥0) (ha : a ∈ Icc s t) := W.2.1 a (pt a ha).1 (pt a ha).2.1 (pt a ha).2.2
    have dw (a : ℝ≥0) (ha : a ∈ Icc s t) : flowLambda L a ≤ 2*d :=
      (Wt.2.2.2.1 a ha.2 (by have := Auxiliary71.time_mono ha.1 (hχ _ ha.2).ne; linarith only [this,htime])).1
    have et (a : ℝ≥0) (ha : a ∈ Icc s t) : eta1 L a ≤ ENNReal.ofReal (ε^2) := by
      have ht' := pt a ha
      have hpb := (H.1.2.2.2 a a.coe_nonneg (by simpa using ht'.1) (hhalf.trans ht'.2.1) ht'.2.2).2.2.2.1
      rw [hε₂]
      apply le_trans _ (ENNReal.ofReal_le_ofReal (dw a ha))
      simpa only [Real.toNNReal_coe] using (le_add_right (le_add_right (le_refl _))).trans hpb
    have Wspr := hv L hL₁ s t hst ht (fun a ha hb => by
      have hrates := (win a ⟨ha,hb⟩).2.1
      linarith [dw a ⟨ha,hb⟩,abs_nonneg (uRate L a),abs_nonneg (vRate L a)])
    have mono : AntitoneOn (fun a : ℝ≥0 => flowG L a) (Icc s t) := fun a ha b hb hab => ((win b hb).2.2.1 a hab (pt a ha).2.1).1
    have sf := shortfall_of_eta hL₁ hst ht hε mono (av L hL₁) et
    have hrange := (hcrud.1 3 (by decide) (by decide)).2.2.2
    have herr : P*(1+h)*Real.sqrt (d/G^3) ≤ 1 := by
      have hvr := Wt.2.1
      change _ ≤ _ - _*(1+P*(1+(10*((6:ℕ)+1:ℝ))*Real.log (1/d))*Real.sqrt (d/G^3)) at hrange
      norm_num at hrange
      dsimp only [h]; rw [one_div, Real.log_inv, mul_neg]
      change |gRate L t| + |vRate L t| + |uRate L t| ≤ 10*d at hvr
      linarith only [hrange,hvr,dsmall,le_abs_self (vRate L t),abs_nonneg (gRate L t),abs_nonneg (uRate L t)]
    let i := k-1
    have hi : i < 6 := by dsimp [i]; omega
    have hik : i+1=k := by dsimp [i]; omega
    have hCS : C i ≤ S := by simpa [C,hi,S] using Finset.single_le_sum (f := Cs) (s := Finset.univ) (fun j _ => (hCs j).le) (Finset.mem_univ ⟨i,hi⟩)
    have hn := one_end_coefficients (hC i hi).le hCS hCv.le hCw.le dpos (by linarith) gg.1 gg.2.1
      (show 0 ≤ h by linarith only [htime,Auxiliary71.time_mono hst (susceptibility_lt_top ht).ne]) (by rfl) herr
    let R (A : Finset Auxiliary74.Site) := ENNReal.ofReal (C i*d^70/G^(2*i+2)*(1+normalizedVolume L s A^i))
    have hu := hLs ⟨i,hi⟩ L ((Finset.le_sup (f := Ls) (Finset.mem_univ _)).trans ((le_max_left _ _).trans hL))
      T H t ht post top s (by norm_num at stime ⊢; exact stime)
    have hrem := (hr L (by omega) T H t ht post top s (by norm_num at stime ⊢; exact stime) i hi).2.2 0 (by decide) |>.1
    have proj := (h_moment_generator L hL₁ s hs).2.2
    have hχs := chi_pos_at hs
    have hden : ENNReal.ofReal (flowG L s*chiReal L s^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos gg.1 (sq_pos_of_pos hχs))).ne'
    have hPair : Auxiliary74.moment L t i 0 ≤ ENNReal.ofReal (G/flowG L t) *
        Auxiliary60.pairEval L s (Auxiliary60.pairLift (fun A B => Auxiliary73.seedU L s t i A * Auxiliary73.seedU L s t 0 B)) := by
      apply pair_one_end hst ht gg.1 gt.1
      intro A B hA hB hAB
      have htu := (tuple L hL₁ s t hst ht A B hA hB hAB).2
      let scale := susceptibility L s^2/(susceptibility L t^2*(A.card:ℝ≥0∞)*B.card)
      have hχ₀ (b : ℝ≥0) : susceptibility L b ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
      have hA₀ : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
      have hB₀ : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.card_ne_zero
      have hn : scale ≠ 0 := (ENNReal.div_pos (pow_ne_zero _ (hχ₀ s)) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hχ _ le_rfl).ne) (by simp)) (by simp))).ne'
      have hf : scale ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top (hχ _ hst).ne) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hχ₀ t)) hA₀) hB₀)
      have hw := independent_card_powers (Auxiliary52.seedLaw L s t) {q | joined A B q ≠ joined B A q} (joined A B) (joined B A) (Auxiliary52.later A) (Auxiliary52.later B)
        (Auxiliary59.measurable_merged A B) (Auxiliary59.measurable_merged B A) (Auxiliary2966.measurable_later A) (Auxiliary2966.measurable_later B)
        (i+1) 1 (fun u v => (ENNReal.mul_le_mul_iff_right hn hf).mp (by simpa only [scale,joined,Auxiliary52.later,Auxiliary52.seedLaw,Set.mem_ofPred_eq,mul_assoc] using htu (i+1) 1 u v))
      simpa only [rawSeed,Auxiliary2965.size,pow_one,Nat.zero_add] using hw
    have hbound := one_end hst ht (av L hL₁ s hs) (fun f => Auxiliary60.normalize_pair_marginal hden ENNReal.ofReal_ne_top (proj.1 f))
      (fun f hf => Auxiliary60.normalize_pair_marginal hden ENNReal.ofReal_ne_top (proj.2.1 f hf))
      hε.le (mul_nonneg (by positivity : 0 ≤ 3*ε) (by linarith only [htime,Auxiliary71.time_mono hst (susceptibility_lt_top ht).ne]) : 0 ≤ 3*ε*h)
      (div_nonneg gg.1.le gt.1.le) (div_nonneg hCv.le gg.1.le) (div_nonneg (hC i hi).le gg.1.le)
      (mul_nonneg hCr.le dpos.le) (et s ⟨le_rfl,hst⟩) (by simpa only [show flowTime L t-flowTime L s = h by linarith only [htime]] using sf)
      (fun A hA => ?_) R (fun A hA => ?_) hrem hPair hn.1 (by
        have hwq := (Wt.2.2.2.1 s hst (by linarith only [htime])).2.1
        dsimp only [G,h] at hn ⊢
        linarith only [(abs_le.mp hwq).2,hn.2])
    · rw [hik] at hbound
      exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left dsmall hCr.le])
    · exact (ENNReal.ofReal_toReal (Wspr.2.1 A hA).1.ne).symm.le.trans (ENNReal.ofReal_le_ofReal ((Wspr.2.1 A hA).2.trans Wspr.2.2.1))
    · have hz := Auxiliary74.z_nonneg ht (i+1)
      have hZ : 0 ≤ normalizedVolume L s (A : Set Auxiliary74.Site) := div_nonneg ENNReal.toReal_nonneg (by linarith [zeta_one_at hs])
      have hr₀ : 0 ≤ C i*d^70/G^(2*i+2)*(1+normalizedVolume L s (A:Set Auxiliary74.Site)^i) := by
        have := hC i hi; have : 0 < G := gg.1; positivity
      rw [← ENNReal.ofReal_add (mul_nonneg (div_nonneg (hC i hi).le gg.1.le) hz) hr₀]
      simpa only [Auxiliary74.z,Nat.add_sub_cancel,Auxiliary73.seedU,Auxiliary52.seedLaw,Auxiliary52.mass,Auxiliary52.later,R,C,dite_eq_left hi,d,G,show 10*(6+1)=70 by decide] using hu A hA
  · left
    have gs := (H.2 s hs half (le_of_not_ge sPost)).1
    have hz := hcrud.2 k (by omega) hk'
    have hpow : (1/2:ℝ)^4 ≤ flowG L s^(k-2) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k-2 ≤ 4)).trans
      (pow_le_pow_left₀ (by norm_num) gs _)
    have hDv : D k ≤ V := Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_range.mpr (by omega))
    have hmul := (le_div_iff₀ (pow_pos (by linarith : 0 < flowG L s) _)).mp hz
    change Auxiliary74.z L t k * flowG L s^(k-2) ≤ D k at hmul
    nlinarith only [hmul, hDv, hV, hCr, mul_le_mul_of_nonneg_left hpow (Auxiliary74.z_nonneg ht k)]

end Z6

end
