module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Proofs.FirstTwoEndDeficitPairMean
import Z6.Assembly.SwitchingLemma
import all Z6.Proofs.VolumeWeightedTwoEndDeficitBound
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.PathSwitchingCollapseIdentity
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Assembly.MomentGenerator
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-! # Volume, pivotal and removal moments on a coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Chord

noncomputable section

abbrev Site := Fin 6 → ℤ

abbrev PairTest := Set Site → Set Site → ℝ≥0∞

@[expose] def pair (L : ℕ) (β : ℝ≥0) : PairTest → ℝ≥0∞ :=
  Auxiliary282.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))

abbrev vol (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  Auxiliary367.Z (zetaReal L β) A

structure MomentBounds (L : ℕ) (β : ℝ≥0) (J : ℕ) (Cmom Cpiv : ℕ → ℝ) : Prop where
  volume (k : ℕ) : 1 ≤ k → k ≤ J →
    (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom k
  pivotal (q : ℕ) : 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
    (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
          (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
        susceptibility L β * (1 + volumeBiased L β (fun A => vol L β A ^ (q + 1))) ^ (1 / 2 : ℝ)

private theorem volume_biased_bound {L J : ℕ} {β : ℝ≥0} {Cmom Cpiv : ℕ → ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hm : MomentBounds L β J Cmom Cpiv)
    (q : ℕ) (hq : q + 1 ≤ J) :
    volumeBiased L β (fun A => vol L β A ^ q) ≤ ENNReal.ofReal (Cmom (q + 1)) := by
  rw [show volumeBiased L β (fun A => vol L β A ^ q) =
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ q)
    from Auxiliary253.volumeBiased_Z_eq hβ q, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_sub_cancel] using
    (hm.volume (q + 1) (by omega) hq))

private theorem vol_nonneg {L J : ℕ} {β : ℝ≥0} {Cmom Cpiv : ℕ → ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hm : MomentBounds L β J Cmom Cpiv)
    (q : ℕ) (hq : q + 1 ≤ J) :
    0 ≤ Cmom (q + 1) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hζ := zero_le_one.trans (one_le_zetaReal hb)
  exact (div_nonneg ENNReal.toReal_nonneg (mul_nonneg hχ.le (pow_nonneg hζ _))).trans
    (hm.volume (q + 1) (by omega) hq)

private theorem pivotal_clock {L J : ℕ} {β : ℝ≥0} {M : ℝ} {Cmom Cpiv : ℕ → ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hh : 1 / 2 ≤ (β : ℝ))
    (hG : 0 < flowG L β) (hM : flowB L β ≤ M)
    (hm : MomentBounds L β J Cmom Cpiv) (q : ℕ) (hq : 1 ≤ q) (hJ : q + 2 ≤ J)
    (U : Finset Site) (u : Site) :
    (∫⁻ ω, ∑' v : clusterOff U ω u,
        ENNReal.ofReal ((pivotalDist (closeAt U ω) u v : ℝ) / clockScale L β) ^ q
      ∂percolationMeasure L β) ≤
      susceptibility L β * ENNReal.ofReal
        (|Cpiv q| * (2 * |M|) ^ q * (1 + Cmom (q + 2)) ^ (1 / 2 : ℝ)) := by
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal
    (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L))
  have hβr : 0 < (β : ℝ) := by linarith
  let c := ((β : ℝ) * flowG L β * chiReal L β)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ^ q * zetaReal L β ^ ((q : ℝ) / 2) ≤ (2 * |M|) ^ q :=
    Auxiliary1005.real_bound hζ hG hχ hh hM
  have hsw : 0 ≤ switchingFactor L β := by
    have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
    exact div_nonneg hj (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβr.le hj)))
  have he (d : ℕ) : ENNReal.ofReal ((d : ℝ) / clockScale L β) ^ q =
      ENNReal.ofReal (c ^ q) *
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * d) ^ q) := by
    have h : (d : ℝ) / clockScale L β = c * ((β : ℝ) * switchingFactor L β * d) := by
      unfold clockScale c
      rw [div_div_eq_mul_div]
      field_simp
    rw [← ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) (show 0 ≤ clockScale L β from div_nonneg (mul_nonneg hG.le hχ.le) hsw)), h, mul_pow, ENNReal.ofReal_mul (pow_nonneg hc _)]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv := volume_biased_bound hβ hm (q + 1) (by omega)
  have hcm := vol_nonneg hβ hm (q + 1) (by omega)
  have hv' := ENNReal.rpow_le_rpow (add_le_add_right hv 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hcm,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hv'
  simp only [ENNReal.ofReal_one] at hv'
  refine (mul_le_mul_right (hm.pivotal q hq (by omega) U u) _).trans ?_
  have hK : c ^ q * (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) ≤ |Cpiv q| * (2 * |M|) ^ q := by
    rw [mul_left_comm]
    exact mul_le_mul (le_abs_self _) hc' (by positivity) (abs_nonneg _)
  calc
    _ = susceptibility L β * (ENNReal.ofReal (c ^ q * (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2))) *
        (1 + volumeBiased L β (fun A => vol L β A ^ (q + 1))) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.ofReal_mul (pow_nonneg hc _)]
      ring
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ |Cpiv q| * (2 * |M|) ^ q)]
      exact mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) hv') _

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : PairTest) :
    pair L β (fun A F => f A F + g A F) = pair L β f + pair L β g :=
  Auxiliary1298.pair_add hβ _ f g

private theorem pair_mul (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞) (hd : d ≠ ⊤) (f : PairTest) :
    pair L β (fun A F => d * f A F) = d * pair L β f :=
  Auxiliary282.pairE_const_mul d hd f

private theorem pair_volume {L J : ℕ} {β : ℝ≥0} {Cmom Cpiv : ℕ → ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (hm : MomentBounds L β J Cmom Cpiv) (q : ℕ) (hq : q + 1 ≤ J) :
    pair L β (fun A F => vol L β A ^ q + vol L β F ^ q) ≤
      ENNReal.ofReal (2 * c₀⁻¹ * Cmom (q + 1)) := by
  have hG := hc₀.trans_le hGc
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  obtain ⟨_, _, hl, hr, _⟩ := moment_generator hL hβ
  let d := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ _))).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  let f (A : Set Site) := vol L β A ^ q
  have hf := volume_biased_bound hβ hm q hq
  have hcm := vol_nonneg hβ hm q hq
  have hD (A : Set Site) :
      ENNReal.ofReal (finLift (attachRate L β 1) A) ≤ ENNReal.ofReal c₀⁻¹ := by
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (inv_anti₀ hc₀ hGc)
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      rw [finLift_coe]
      exact Auxiliary45.attachRate_one_le_inv_flowG hL hβ hG F
    · simp only [finLift, hA, dite_false]
      positivity
  have hbound : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K) ≤
      ENNReal.ofReal (c₀⁻¹ * Cmom (q + 1)) := by
    calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal c₀⁻¹ * f K) :=
          Auxiliary416.volumeBiased_mono_pt (fun A => mul_le_mul_left (hD A) _)
      _ = ENNReal.ofReal c₀⁻¹ * volumeBiased L β f :=
          volumeBiased_const_mul hβ _ _
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le)]
        exact mul_le_mul_right hf _
  have hleft : pair L β (fun A _ => f A) =
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K) := by
    unfold pair Auxiliary282.pairE
    rw [hl, show ENNReal.ofReal (flowG L β * chiReal L β ^ 2) = d from rfl,
      Auxiliary416.mul_div_cancel_left_ennreal _ hd hdt]
  have hright : pair L β (fun _ F => f F) =
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K) := by
    unfold pair Auxiliary282.pairE
    rw [hr f (fun z K => Auxiliary416.Z_shift_inv _ q z K),
      show ENNReal.ofReal (flowG L β * chiReal L β ^ 2) = d from rfl,
      Auxiliary416.mul_div_cancel_left_ennreal _ hd hdt]
  change pair L β (fun A F => f A + f F) ≤ _
  rw [pair_add hβ, hleft, hright]
  refine (add_le_add hbound hbound).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem single_pivotal {L J : ℕ} {β : ℝ≥0} {M : ℝ} {Cmom Cpiv : ℕ → ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hh : 1 / 2 ≤ (β : ℝ))
    (hG : 0 < flowG L β) (hM : flowB L β ≤ M)
    (hm : MomentBounds L β J Cmom Cpiv) (q : ℕ) (hq : 1 ≤ q) (hJ : q + 2 ≤ J) :
    Auxiliary367.singlePow L β q ≤ ENNReal.ofReal
      (|Cpiv q| * (2 * |M|) ^ q * (1 + Cmom (q + 2)) ^ (1 / 2 : ℝ) / flowG L β) := by
  let R := |Cpiv q| * (2 * |M|) ^ q * (1 + Cmom (q + 2)) ^ (1 / 2 : ℝ)
  have hk := Auxiliary1005.key L hL β hβ (clockScale L β) q R
    (fun U u _ => by
      simpa only [ENNReal.rpow_natCast] using pivotal_clock hβ hh hG hM hm q hq hJ U u)
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  unfold Auxiliary367.singlePow Auxiliary367.J Auxiliary367.size Auxiliary367.dist
  rw [Auxiliary1197.single_eq_marked hβ (clockScale L β) (fun x => x ^ q)]
  simp only [ENNReal.rpow_natCast] at hk
  refine (ENNReal.div_le_div_right hk _).trans_eq ?_
  rw [hχe, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
  rfl

private def removalRow (L : ℕ) (β : ℝ≥0) (A : Finset Site) (a : Site) : ℝ≥0∞ :=
  ∑ c ∈ A, Auxiliary533.psiE L β A a c

private theorem removalRow_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (a z : Site) :
    removalRow L β (A.image (· + z)) (a + z) = removalRow L β A a := by
  unfold removalRow
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  exact Finset.sum_congr rfl fun c _ => Auxiliary533.psiE_image L β A a c z

private theorem root_weight_sum (L : ℕ) (A : Finset Site) (x : Site) :
    (∑' a : ↥A, ENNReal.ofReal (interaction L (x - a))) =
      ENNReal.ofReal (attachWeight L A x) := by
  rw [Finset.tsum_subtype A (fun a => ENNReal.ofReal (interaction L (x - a))), attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]

private theorem sum_removalRows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑ a ∈ A, removalRow L β A a) = ENNReal.ofReal (boundaryDeficit L β A 1 1) := by
  let I := {i : Site // i ∉ A}
  have hsplit (a c : Site) (i j : I) :
      ENNReal.ofReal (interaction L ((i : Site) - a) * interaction L ((j : Site) - c) *
          offDeficit L β A 1 1 i j) =
        ENNReal.ofReal (interaction L ((i : Site) - a)) *
          (ENNReal.ofReal (interaction L ((j : Site) - c)) *
            ENNReal.ofReal (offDeficit L β A 1 1 i j)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
  have hrow (a : Site) :
      removalRow L β A a =
        ∑' i : I, ENNReal.ofReal (interaction L ((i : Site) - a)) *
          ∑' j : I, ENNReal.ofReal (attachWeight L A j) *
            ENNReal.ofReal (offDeficit L β A 1 1 i j) := by
    unfold removalRow Auxiliary533.psiE
    rw [← Finset.tsum_subtype A]
    simp_rw [hsplit]
    rw [tsum_comm]
    refine tsum_congr fun i => ?_
    simp_rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_comm]
    refine tsum_congr fun j => ?_
    rw [ENNReal.tsum_mul_right, root_weight_sum]
  simp_rw [hrow]
  rw [← Finset.tsum_subtype A, tsum_comm]
  have hcombine (i : I) :
      (∑' a : ↥A, ENNReal.ofReal (interaction L ((i : Site) - a)) *
        ∑' j : I, ENNReal.ofReal (attachWeight L A j) *
          ENNReal.ofReal (offDeficit L β A 1 1 i j)) =
      ∑' j : I, ENNReal.ofReal
        (attachWeight L A i * attachWeight L A j * offDeficit L β A 1 1 i j) := by
    rw [ENNReal.tsum_mul_right, root_weight_sum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (attachWeight_nonneg L A i),
      ENNReal.ofReal_mul (attachWeight_nonneg L A j)]
  simp_rw [hcombine, boundaryDeficit]
  let S := Auxiliary47.attachCandidatesOff L A
  let f (i j : I) := attachWeight L A i * attachWeight L A j * offDeficit L β A 1 1 i j
  have hz₁ (i : I) (hi : i ∉ S) (j : I) : f i j = 0 := by
    simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A i hi]
  have hz₂ (j : I) (hj : j ∉ S) (i : I) : f i j = 0 := by
    simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A j hj]
  have hf (i j : I) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A i) (attachWeight_nonneg L A j))
      (Auxiliary47.offDeficit_nonneg hβ A 1 1 le_rfl le_rfl i j)
  change (∑' i : I, ∑' j : I, ENNReal.ofReal (f i j)) =
    ENNReal.ofReal (∑' i : I, ∑' j : I, f i j)
  rw [Auxiliary47.double_tsum_eq_finite S f hz₁ hz₂,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hf i j)]
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hf i j), tsum_eq_sum (s := S)]
    intro j hj
    simp [hz₂ j hj]
  · intro i hi
    simp [hz₁ i hi]

private theorem removal_deficit_mass {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, finLift (fun A => removalRow L β A 0) (cluster ω 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (lossQ L β) := by
  let f (a : Site) (K : Set Site) :=
    finLift (fun A => removalRow L β A a) K / (K.encard : ℝ≥0∞)
  have hf (x a : Site) : Measurable fun ω => f a (cluster ω x) :=
    ((Auxiliary59.measurable_finLift_ennreal _).comp (Bridge.measurable_cluster x)).div
      (Auxiliary2965.measurable_size x)
  have hshift (a z : Site) (K : Set Site) : f (a + z) ((· + z) '' K) = f a K := by
    unfold f
    rw [(add_left_injective z).encard_image]
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      rw [← Finset.coe_image, finLift_coe, finLift_coe, removalRow_translate]
    · have hK' : ¬ ((· + z) '' K).Finite := fun h =>
        hK ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
      simp only [finLift, hK, hK', dite_false]
  -- Transport the root over its cluster with the inverse-volume weight.
  have htransport := Auxiliary2965.reroot_rows L β (fun _ a K => f a K) hf (fun _ => hshift)
  have hright :
      (∫⁻ ω, Auxiliary2965.size (cluster ω 0) * f 0 (cluster ω 0) ∂percolationMeasure L β) =
        ∫⁻ ω, finLift (fun A => removalRow L β A 0) (cluster ω 0) ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hzero := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    unfold f Auxiliary2965.size
    rw [mul_comm, ENNReal.div_mul_cancel hzero hfin]
  let g (K : Set Site) := finLift (fun A => boundaryDeficit L β A 1 1) K /
    (K.encard : ℝ≥0∞).toReal
  let h (K : Set Site) := finLift (fun A => ENNReal.ofReal (boundaryDeficit L β A 1 1)) K /
    (K.encard : ℝ≥0∞)
  have hleft :
      (∫⁻ ω, ∑' a : Site, (if a ∈ cluster ω 0 then f a (cluster ω 0) else 0)
        ∂percolationMeasure L β) =
      ∫⁻ ω, h (cluster ω 0) ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    rw [← hA]
    change (∑' a : Site, (A : Set Site).indicator (fun a => f a A) a) = _
    rw [← tsum_subtype]
    change (∑' a : ↥A, f a A) = _
    rw [Finset.tsum_subtype A (fun a => f a A)]
    simp only [f, h, finLift_coe, div_eq_mul_inv, ← Finset.sum_mul, sum_removalRows hβ]
  have hpoint :
      ∀ᵐ ω ∂percolationMeasure L β, h (cluster ω 0) = ENNReal.ofReal (g (cluster ω 0)) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hc : 0 < (A.card : ℝ) := by
      have hmem := mem_cluster_self ω 0
      rw [← hA] at hmem
      exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩
    rw [← hA]
    simp only [g, h, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast]
  have hnonneg (K : Set Site) : 0 ≤ g K := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    unfold finLift
    split_ifs with hK
    · exact Auxiliary47.boundaryDeficit_nonneg_of_off L β
        (fun U k l hk hl i j => Auxiliary47.offDeficit_nonneg hβ U k l hk hl i j)
        hK.toFinset 1 1 le_rfl le_rfl
    · exact le_rfl
  have hgi : Integrable (fun ω => g (cluster ω 0)) (percolationMeasure L β) := by
    have hm : Measurable fun ω => h (cluster ω 0) :=
      ((Auxiliary59.measurable_finLift_ennreal _).comp (Bridge.measurable_cluster 0)).div
        measurable_encard_cluster
    refine ⟨(hm.ennreal_toReal.aemeasurable.congr (hpoint.mono fun ω hω => by
      change (h (cluster ω 0)).toReal = _
      rw [hω, ENNReal.toReal_ofReal (hnonneg _)])).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let χ := (susceptibility L β).toReal
    have hle : (∫⁻ ω, ‖g (cluster ω 0)‖ₑ ∂percolationMeasure L β) ≤
        ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal (χ ^ 2)
          ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
      obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
      have hcard : (1 : ℝ) ≤ A.card := by
        have hmem := mem_cluster_self ω 0
        rw [← hA] at hmem
        exact_mod_cast Finset.one_le_card.mpr ⟨0, hmem⟩
      rw [← hA, Real.eNorm_eq_ofReal (hnonneg _)]
      simp only [g, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (div_le_self ?_ hcard).trans (Auxiliary47.boundaryDeficit_one_le_card_sq hL hβ A)
      exact Auxiliary47.boundaryDeficit_nonneg_of_off L β
        (fun U k l hk hl i j => Auxiliary47.offDeficit_nonneg hβ U k l hk hl i j) A 1 1 le_rfl le_rfl
    rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 2)] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (volumeMoment_lt_top hβ 2) ENNReal.ofReal_lt_top)
  rw [← hright, ← htransport, hleft, lintegral_congr_ae hpoint]
  exact (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω => hnonneg _)).symm

private theorem interaction_sum_le_one {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (c : Site) :
    (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L ((i : Site) - c))) ≤ 1 := by
  calc
    _ ≤ ∑' i : Site, ENNReal.ofReal (interaction L (i - c)) :=
      CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
    _ = 1 := by
      trans ∑' i : Site, ENNReal.ofReal (interaction L i)
      · exact (Equiv.subRight c).tsum_eq (fun i => ENNReal.ofReal (interaction L i))
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem deficit_weight_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (c : Site) :
    (∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
      ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
        offDeficit L β A 1 1 i j)) ≤ ENNReal.ofReal (chiReal L β ^ 2) := by
  have hkernel (i j : Site) : offDeficit L β A 1 1 i j ≤ chiReal L β ^ 2 := by
    simpa only [volumeMoment_one, chiReal_coe, pow_two] using
      Auxiliary271.offDeficit_le hβ A 1 1 le_rfl le_rfl i j
  calc
    _ ≤ ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
        ENNReal.ofReal (interaction L i) * ENNReal.ofReal (interaction L ((j : Site) - c)) *
          ENNReal.ofReal (chiReal L β ^ 2) := by
      refine tsum_le_tsum fun i => tsum_le_tsum fun j => ?_
      rw [← ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
        ← ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
          (Bridge.interaction_nonneg L _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hkernel i j)
        (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)))
    _ = (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L i)) *
        ((∑' j : {j : Site // j ∉ A}, ENNReal.ofReal (interaction L ((j : Site) - c))) *
          ENNReal.ofReal (chiReal L β ^ 2)) := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      have hzero := interaction_sum_le_one hL A 0
      simp only [sub_zero] at hzero
      calc
        _ ≤ 1 * (1 * ENNReal.ofReal (chiReal L β ^ 2)) :=
          mul_le_mul' hzero (mul_le_mul_left (interaction_sum_le_one hL A c) _)
        _ = _ := by simp

private theorem removal_integral_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : (Bond → Bool) → Site → ℝ≥0∞) :
    (∫⁻ ω, finLift (fun A : Finset Site =>
      ∑ c ∈ A, F ω c *
        ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
          ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
            offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (chiReal L β ^ 2) *
        (∫⁻ ω, ∑' c : cluster ω 0, F ω c ∂percolationMeasure L β) := by
  classical
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hω (by rw [h]; rfl)
  have hsum : (∑' c : (hfin.toFinset : Set Site), F ω c) = ∑ c ∈ hfin.toFinset, F ω c :=
    Finset.tsum_subtype hfin.toFinset (F ω)
  rw [← hfin.coe_toFinset, finLift_coe, hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ =>
    (mul_le_mul_right (deficit_weight_le hL hβ hfin.toFinset c) (F ω c)).trans_eq
      (mul_comm _ _)

/-- A power cutoff for a nonnegative variable, with the error paid by a higher moment. -/
private theorem pow_cutoff {j ε : ℝ} (hj : 0 < j) (x : ℝ≥0∞) (r k : ℕ) :
    x ^ r ≤ ENNReal.ofReal (j ^ (-ε * r)) + ENNReal.ofReal (j ^ (ε * k)) * x ^ (r + k) := by
  let t := ENNReal.ofReal (j ^ (-ε))
  have ht (q : ℕ) : t ^ q = ENNReal.ofReal (j ^ (-ε * q)) := by
    unfold t
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hj.le]
  by_cases hx : x ≤ t
  · exact (pow_le_pow_left₀ zero_le hx r).trans ((ht r).le.trans le_self_add)
  · have h1 : 1 ≤ ENNReal.ofReal (j ^ (ε * k)) * x ^ k := by
      have h := mul_le_mul_right (pow_le_pow_left₀ zero_le (le_of_not_ge hx) k)
        (ENNReal.ofReal (j ^ (ε * k)))
      rw [ht, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hj,
        show ε * k + -ε * k = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one] at h
      exact h
    refine le_add_left ((le_mul_of_one_le_right zero_le h1).trans_eq ?_)
    rw [pow_add]
    ring

private def removalMoment (L : ℕ) (β : ℝ≥0) (F : (Bond → Bool) → Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, finLift (fun A => ∑ c ∈ A, F ω c * Auxiliary533.psiE L β A 0 c)
    (cluster ω 0) ∂percolationMeasure L β

private theorem removalMoment_const (L : ℕ) (β : ℝ≥0) (t : ℝ≥0∞) (ht : t ≠ ⊤)
    (F : (Bond → Bool) → Site → ℝ≥0∞) :
    removalMoment L β (fun ω c => t * F ω c) = t * removalMoment L β F := by
  unfold removalMoment
  rw [← lintegral_const_mul' _ _ ht]
  refine lintegral_congr fun ω => ?_
  by_cases hA : (cluster ω 0).Finite
  · simp only [finLift, hA, dite_true, Finset.mul_sum, mul_assoc]
  · simp only [finLift, hA, dite_false, mul_zero]

private theorem removalMoment_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : (Bond → Bool) → Site → ℝ≥0∞) (hF : ∀ c, Measurable (fun ω => F ω c)) :
    removalMoment L β (fun ω c => F ω c + H ω c) =
      removalMoment L β F + removalMoment L β H := by
  have hm : AEMeasurable (fun ω => finLift (fun A => ∑ c ∈ A, F ω c * Auxiliary533.psiE L β A 0 c)
      (cluster ω 0)) (percolationMeasure L β) := by
    apply aemeasurable_comp_cluster hβ
    intro A
    simp only [finLift_coe]
    exact Finset.measurable_sum _ (fun c _ => (hF c).mul_const _)
  unfold removalMoment
  rw [← lintegral_add_left' hm]
  refine lintegral_congr fun ω => ?_
  by_cases hA : (cluster ω 0).Finite
  · simp only [finLift, hA, dite_true, add_mul, Finset.sum_add_distrib]
  · simp only [finLift, hA, dite_false, add_zero]

private theorem removalMoment_mono {L : ℕ} {β : ℝ≥0} {F H : (Bond → Bool) → Site → ℝ≥0∞}
    (hFH : ∀ ω c, F ω c ≤ H ω c) : removalMoment L β F ≤ removalMoment L β H := by
  apply lintegral_mono
  intro ω
  by_cases hA : (cluster ω 0).Finite
  · simp only [finLift, hA, dite_true]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_left (hFH ω c) _
  · simp only [finLift, hA, dite_false, le_refl]

private theorem switching_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < switchingFactor L β :=
  div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (NNReal.coe_pos.mpr hβ) (entryJ_pos hL))))

private theorem first_mean {L J : ℕ} {β : ℝ≥0} {j c₀ C₀ M ε : ℝ} {Cmom Cpiv : ℕ → ℝ} {k : ℕ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hhalf : 1 / 2 ≤ (β : ℝ)) (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (hM : flowB L β ≤ M) (hj : 0 < j) (hj₁ : j ≤ 1) (hε : 0 ≤ ε)
    (hk : 1 ≤ ε * (k : ℝ)) (hJ : k + 3 ≤ J)
    (hC₀ : 0 ≤ C₀)
    (hloss : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j)
    (hm : MomentBounds L β J Cmom Cpiv) :
    let R := |Cpiv (1 + k)| * (2 * |M|) ^ (1 + k) * (1 + Cmom (1 + k + 2)) ^ (1 / 2 : ℝ)
    pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal ((C₀ + R / c₀ ^ 2) * j ^ (1 - ε)) := by
  intro R
  have hbpos : 0 < (β : ℝ) := by linarith
  have hb : 0 < β := NNReal.coe_pos.mp hbpos
  have hG := hc₀.trans_le hGc
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hsw := switching_pos hL hb
  let n := clockScale L β
  have hn : 0 < n := div_pos (mul_pos hG hχ) hsw
  let X (ω : Bond → Bool) (u : Site) := ENNReal.ofReal ((pivotalDist ω 0 u : ℝ) / n)
  let D := flowG L β ^ 2 * chiReal L β ^ 3
  have hD : 0 < D := by unfold D; positivity
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hq : 1 + k + 2 ≤ J := by omega
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by
      linarith [vol_nonneg hβ hm (1 + k + 1) (by omega)]) _)
  have hroot :
      (∫⁻ ω, ∑' u : cluster ω 0, X ω u ^ (1 + k) ∂percolationMeasure L β) ≤
        susceptibility L β * ENNReal.ofReal R := by
    refine le_trans (le_of_eq ?_) (pivotal_clock hβ hhalf hG hM hm (1+k) (by omega) hq ∅ 0)
    refine lintegral_congr fun ω => ?_
    rw [Auxiliary271.closeAt_empty]
    have he : clusterOff ∅ ω (0 : Site) = cluster ω 0 :=
      (clusterOff_of_notMem (Finset.notMem_empty _) ω).trans (by rw [Auxiliary271.closeAt_empty])
    exact congrArg (fun S : Set Site => ∑' u : S, X ω u ^ (1 + k)) he.symm
  have hhigh : removalMoment L β (fun ω u => X ω u ^ (1 + k)) / ENNReal.ofReal D ≤
      ENNReal.ofReal (R / c₀ ^ 2) := by
    have hraw := (removal_integral_le hL hβ (fun ω u => X ω u ^ (1 + k))).trans
      (mul_le_mul_right hroot _)
    have hraw' : removalMoment L β (fun ω u => X ω u ^ (1 + k)) ≤
        ENNReal.ofReal (chiReal L β ^ 2) * (susceptibility L β * ENNReal.ofReal R) := by
      simpa only [removalMoment, Auxiliary533.psiE, sub_zero] using hraw
    refine (ENNReal.div_le_div_right hraw' _).trans ?_
    rw [hχe, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_div_of_pos hD]
    apply ENNReal.ofReal_le_ofReal
    calc _ = R / flowG L β ^ 2 := by unfold D; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hR (pow_pos hc₀ _) (pow_le_pow_left₀ hc₀.le hGc _)
  have hmass : removalMoment L β (fun _ _ => 1) / ENNReal.ofReal D ≤ ENNReal.ofReal (C₀ * j) := by
    change (∫⁻ ω, finLift (fun A => ∑ c ∈ A, 1 * Auxiliary533.psiE L β A 0 c)
      (cluster ω 0) ∂percolationMeasure L β) / ENNReal.ofReal D ≤ _
    simp only [one_mul]
    change (∫⁻ ω, finLift (fun A => removalRow L β A 0) (cluster ω 0)
      ∂percolationMeasure L β) / ENNReal.ofReal D ≤ _
    rw [removal_deficit_mass hL hβ, ← ENNReal.ofReal_div_of_pos hD]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) hD.le).trans hloss)
  have hcap : removalMoment L β X ≤ ENNReal.ofReal (j ^ (-ε)) * removalMoment L β (fun _ _ => 1) +
      ENNReal.ofReal (j ^ (ε * k)) * removalMoment L β (fun ω u => X ω u ^ (1 + k)) := by
    rw [← removalMoment_const _ _ _ ENNReal.ofReal_ne_top,
      ← removalMoment_const _ _ _ ENNReal.ofReal_ne_top,
      ← removalMoment_add hβ _ _ (fun _ => measurable_const)]
    refine removalMoment_mono (fun ω u => ?_)
    simpa only [pow_one, Nat.cast_one, mul_one] using pow_cutoff (ε := ε) hj (X ω u) 1 k
  have hnorm : removalMoment L β X / ENNReal.ofReal D ≤
      ENNReal.ofReal ((C₀ + R / c₀ ^ 2) * j ^ (1 - ε)) := by
    refine (ENNReal.div_le_div_right hcap _).trans ?_
    rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    refine (add_le_add (mul_le_mul_right hmass _) (mul_le_mul_right hhigh _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ j ^ (-ε)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ j ^ (ε * k)), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : j ^ (-ε) * j = j ^ (1 - ε) := by
      nth_rw 2 [← Real.rpow_one j]
      rw [← Real.rpow_add hj]
      congr 1
      ring
    rw [mul_left_comm (j ^ (-ε)), he, mul_comm (j ^ (ε * k)), add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by linarith : 1 - ε ≤ ε * (k : ℝ)))
      (div_nonneg hR (sq_nonneg c₀))) _
  have hcollapse := path_switching_collapse_identity_of_inputs
    (fun _ hL _ hβ₀ hβ => switching_lemma hL hβ₀ hβ)
    (path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ => pivotal_path_order))
    L hL β hb hβ 2
  have hext (A : Finset Site) (b c z : Site) :
      Auxiliary533.psiE L β (A.map (Equiv.addLeft z).toEmbedding) (z + b) (z + c) =
        Auxiliary533.psiE L β A b c := by
    have h : A.map (Equiv.addLeft z).toEmbedding = A.image (· + z) := by
      ext y
      simp [add_comm]
    rw [h, add_comm z b, add_comm z c]
    exact Auxiliary533.psiE_image L β A b c z
  have hcol := (hcollapse.1 (fun A b c _ => Auxiliary533.psiE L β A b c)
    ⟨fun _ _ _ => measurable_const, fun A b c _ z => hext A b c z⟩).1
  have heq : Auxiliary533.Hnum L β (flowG L β * chiReal L β / switchingFactor L β) =
      removalMoment L β X := by simp [Auxiliary533.Hnum, removalMoment, X, n, clockScale, Auxiliary533.psiE]
  have hfinite : Auxiliary533.Hnum L β (flowG L β * chiReal L β / switchingFactor L β) /
      ENNReal.ofReal D ≠ ⊤ := by
    rw [heq]
    exact (hnorm.trans_lt ENNReal.ofReal_lt_top).ne
  refine (Auxiliary533.key hL hβ hb hcol hfinite).2.le.trans ?_
  rw [heq]
  exact hnorm

end
end Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Chord
end Z6
