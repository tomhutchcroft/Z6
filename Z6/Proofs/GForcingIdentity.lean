module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.GForcingIdentityAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import all Z6.Proofs.RankOnePathDeficitLossIdentities
/-!
# Forcing identity for g

The two-root derivative, box limit and conditioning are in GForcingIdentityAux. The generator and
independence inputs give the first derivative by attachment normalization. The moment generator
normalizes the variance. Box truncation gives eventual agreement for the two roots and uniform
integrability controls their squared volumes. We dominate the merger terms at the right endpoint
of a compact subcritical interval.
-/
@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary819

open Auxiliary2965 Auxiliary818
open Classical
noncomputable section

variable {L : ℕ} {β : ℝ≥0}

private theorem agree_of_box
    (h : ∀ (n R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (Auxiliary818.window (boxSites n) ω) x = cluster ω x)
    (ω : Config) (x : Site) (hf : (cluster ω x).Finite) :
    ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) x = cluster ω x := by
  obtain ⟨R,hR⟩ := (eventually_subset_boxSites (hf.image (fun y => y - x))).exists
  have hr (y) (hy : y ∈ cluster ω x) : ∀ i, |y i - x i| ≤ (R : ℤ) :=
    (mem_boxSites R (y - x)).mp (hR ⟨y,hy,rfl⟩)
  have hm : ∀ᶠ n : ℕ in atTop, ∀ i, |x i| + R + L ≤ (n : ℤ) := by
    apply eventually_all.2
    intro i
    filter_upwards [eventually_ge_atTop ((x i).natAbs + R + L)] with n hn
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  exact hm.mono fun n hn => h n R x ω hn hr

private theorem second_moment_of_tail
    (ht : Tendsto (fun M : ℕ => ⨆ (b : ℝ≥0) (_ : b ≤ β),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ vol ω 0 ^ 2}, vol ω 0 ^ 2 ∂percolationMeasure L b)
      atTop (𝓝 0)) : volumeMoment L β 2 < ⊤ := by
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))).exists
  let S := {ω | (M : ℝ≥0∞) ≤ vol ω 0 ^ 2}
  have hs : MeasurableSet S := measurableSet_le measurable_const ((Auxiliary2965.measurable_size 0).pow_const 2)
  change (∫⁻ ω, vol ω 0 ^ 2 ∂percolationMeasure L β) < ⊤
  rw [← lintegral_add_compl _ hs]
  refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt ?_ hM, ?_⟩
  · exact le_iSup₂_of_le β le_rfl le_rfl
  have hb : ∀ᵐ ω ∂(percolationMeasure L β).restrict Sᶜ, vol ω 0 ^ 2 ≤ (M : ℝ≥0∞) :=
    (ae_restrict_mem hs.compl).mono fun _ h => (lt_of_not_ge h).le
  apply lt_of_le_of_lt (lintegral_mono_ae hb)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

private def joint (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x y : Site) :=
  ∫⁻ ω, score x y (closeAt A ω) ∂percolationMeasure L β

private theorem joint_eq (A : Finset Site) (x y : {z : Site // z ∉ A}) :
    joint L β A x y = ∫⁻ ω in {ω | clusterOff A ω x ≠ clusterOff A ω y},
      ((clusterOff A ω x).encard : ℝ≥0∞) ^ 1 *
        ((clusterOff A ω y).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β := by
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct A x y)]
  refine lintegral_congr fun ω => ?_
  simp only [score, value, vol, size, rel, indicator_apply, mem_ofPred_eq, pow_one,
    clusterOff_of_notMem x.2, clusterOff_of_notMem y.2, ne_eq, eq_comm (a := cluster _ (x : Site)),
    Auxiliary818.cluster_eq_iff_mem, ite_not]

private theorem joint_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (x y : {z : Site // z ∉ A}) :
    joint L β A x y ≠ ⊤ := by
  rw [joint_eq A x y, Auxiliary47.offJoint_one_eq_tsum_pair]
  exact Auxiliary47.pairEvent_sum_ne_top hβ A x y

private theorem offGain_expand (A : Finset Site) :
    offGain L β A =
      ∑ x ∈ Auxiliary47.attachCandidatesOff L A, ∑ y ∈ Auxiliary47.attachCandidatesOff L A,
        ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
          joint L β A x y := by
  let S := Auxiliary47.attachCandidatesOff L A
  let W (x : {x : Site // x ∉ A}) := ENNReal.ofReal (attachWeight L A x)
  let f (x y : {x : Site // x ∉ A}) (ω : Config) :=
    W x * W y * score x y (closeAt A ω)
  have hW (x) (hx : x ∉ S) : W x = 0 := by
    simp [W, Auxiliary47.attachWeight_zero_of_notMem_off L A x hx]
  have he (ω : Config) : apart L A (closeAt A ω) = ∑ x ∈ S, ∑ y ∈ S, f x y ω := by
    change (∑' x, ∑' y, f x y ω) = _
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [f, hW x hx])]
    exact Finset.sum_congr rfl fun x _ => tsum_eq_sum (fun y hy => by simp [f, hW y hy])
  have hs (x y : {x : Site // x ∉ A}) : Measurable (fun ω => score x y (closeAt A ω)) :=
    (measurable_score x y).comp (measurable_closeAt A)
  have hm (x y) : Measurable (f x y) := measurable_const.mul (hs x y)
  unfold offGain
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun x _ => (Finset.measurable_fun_sum S (fun y _ => hm x y)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_finsetSum _ (fun y _ => (hm x y))]
  exact Finset.sum_congr rfl fun y _ => lintegral_const_mul _ (hs x y)

private theorem offGain_real (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (offGain L β A).toReal + boundaryDeficit L β A 1 1 = (attachMoment L β A 1).toReal ^ 2 := by
  let S := Auxiliary47.attachCandidatesOff L A
  have hz (x) (hx : x ∉ S) := Auxiliary47.attachWeight_zero_of_notMem_off L A x hx
  have hs : (attachMoment L β A 1).toReal =
      ∑ x ∈ S, attachWeight L A x * (offMoment L β A 1 x).toReal := by
    unfold attachMoment
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]), ENNReal.toReal_sum
      (fun (x : {z : Site // z ∉ A}) _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Auxiliary47.offMoment_lt_top hβ A 1 x).ne)]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg _ _ _)]
  have hn (x y : {z : Site // z ∉ A}) :
      ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
        joint L β A x y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (joint_fin hβ A x y)
  rw [hs, sq, Finset.sum_mul, boundaryDeficit, Auxiliary47.double_tsum_eq_finite S _
    (fun x hx y => by simp [hz x hx]) (fun y hy x => by simp [hz y hy]), offGain_expand,
    ENNReal.toReal_sum (fun x _ => by simp [hn]), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_sum (fun y _ => hn x y), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg _ _ _),
    ENNReal.toReal_ofReal (attachWeight_nonneg _ _ _), joint_eq A x y, offDeficit]
  ring

private theorem integrable_q (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) :=
  Auxiliary555.integrable_fin hβ _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun A => Auxiliary555.bd_nonneg hβ A 1 1 le_rfl le_rfl) (Auxiliary555.bd11_cube hβ)

private def rateAt (L : ℕ) (β : ℝ≥0) (ω : Config) :=
  finLift (attachRate L β 1) (cluster ω 0)

private def centered (L : ℕ) (β : ℝ≥0) (ω : Config) :=
  vol ω 0 * ENNReal.ofReal ((rateAt L β ω - 1) ^ 2)

private theorem eta_integral (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    eta1 L β < ⊤ ∧
    Integrable (fun ω => aReal ω * (rateAt L β ω - 1)^2) (percolationMeasure L β) ∧
    (∫ ω, aReal ω * (rateAt L β ω - 1)^2 ∂percolationMeasure L β) =
      (eta1 L β).toReal * chiReal L β := by
  let μ := percolationMeasure L β
  have hG := flowG_pos_of_normalization hβ hmean
  have he : eta1 L β = (∫⁻ ω, centered L β ω ∂μ) / susceptibility L β := by
    rw [eta1, hmean, volumeBiased]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_finite_clusters hβ] with ω hω
    simp [centered, rateAt, vol, size, finLift, hω 0]
  have hm : AEMeasurable (centered L β) μ :=
    aemeasurable_comp_cluster' hβ fun K =>
      size K * ENNReal.ofReal ((finLift (attachRate L β 1) K - 1) ^ 2)
  let C := ENNReal.ofReal (((flowG L β)⁻¹ + 1)^2)
  have hf : (∫⁻ ω, centered L β ω ∂μ) < ⊤ := by
    have hbound (ω : Config) : centered L β ω ≤ vol ω 0 * C := by
      obtain ⟨h₁,h₂⟩ := Auxiliary49.finLift_attachRate_one_bounds hL hβ hG (cluster ω 0)
      unfold centered rateAt C
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      apply sq_le_sq.mpr
      rw [abs_of_pos (show 0 < (flowG L β)⁻¹ + 1 by positivity)]
      exact abs_le.2 ⟨by linarith [inv_pos.mpr hG], by linarith⟩
    apply lt_of_le_of_lt (lintegral_mono hbound)
    unfold vol
    rw [lintegral_mul_const _ (Auxiliary2965.measurable_size 0)]
    exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) ENNReal.ofReal_lt_top
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hχ₀ := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [he]
  refine ⟨ENNReal.div_lt_top hf.ne hχ₀, ?_⟩
  have hr (ω) : aReal ω * (rateAt L β ω - 1)^2 = (centered L β ω).toReal := by
    rw [centered, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  simp_rw [hr]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf.ne, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf.ne), ENNReal.toReal_div, ← chiReal_coe,
    div_mul_cancel₀ _ hχ.ne']

private theorem weighted_square (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    (∫ ω, aReal ω * (rateAt L β ω)^2 ∂percolationMeasure L β) =
      ((eta1 L β).toReal + 1) * chiReal L β := by
  obtain ⟨_,hi,he⟩ := eta_integral hL hβ hmean
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hD : Integrable (fun ω => aReal ω * rateAt L β ω) (percolationMeasure L β) :=
    Auxiliary49.integrable_weight_of_volumeBiasedReal_ne_zero _ (hmean ▸ one_ne_zero)
  have ha : Integrable aReal (percolationMeasure L β) := Auxiliary49.integrable_root_card hβ
  have hI : (∫ ω, aReal ω ∂percolationMeasure L β) = chiReal L β := by
    simpa only [pow_one, volumeMoment_one, chiReal_coe] using (integral_aReal_pow hβ 1).2
  have hJ : (∫ ω, aReal ω * rateAt L β ω ∂percolationMeasure L β) = chiReal L β :=
    (div_eq_one_iff_eq hχ.ne').mp hmean
  have eq (ω) : aReal ω * (rateAt L β ω)^2 =
      aReal ω * (rateAt L β ω - 1)^2 + 2 * (aReal ω * rateAt L β ω) - aReal ω := by ring
  simp_rw [eq]
  have hadd : Integrable (fun ω => aReal ω * (rateAt L β ω - 1)^2 +
      2 * (aReal ω * rateAt L β ω)) (percolationMeasure L β) := hi.add (hD.const_mul 2)
  rw [integral_sub hadd ha, integral_add hi (hD.const_mul 2),
    integral_const_mul, hJ, he, hI]
  ring

private theorem scale_square {a g c : ℝ} (s : ℝ) (ha : 0 < a) (hg : 0 < g) (hc : 0 < c) :
    s ^ 2 / a = (g * c) ^ 2 * (a * (s / (g * a * c)) ^ 2) := by
  field_simp

private theorem gain_real (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hf : gain L β < ⊤) (he : gain L β = clusterAverage L β (finLift (offGain L β))) :
    (gain L β).toReal + lossQ L β =
      flowG L β ^ 2 * chiReal L β ^ 3 * ((eta1 L β).toReal + 1) := by
  let μ := percolationMeasure L β
  let F (K : Set Site) := finLift (offGain L β) K / size K
  let Q (K : Set Site) := finLift (fun A => boundaryDeficit L β A 1 1) K / (size K).toReal
  have hF : (∫⁻ ω, F (cluster ω 0) ∂μ) ≠ ⊤ := by
    rw [he] at hf
    exact hf.ne
  have hm := aemeasurable_comp_cluster' hβ F
  have hG := flowG_pos_of_normalization hβ hmean
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hi : Integrable (fun ω => (F (cluster ω 0)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm hF
  have hq : Integrable (fun ω => Q (cluster ω 0)) μ := integrable_q hβ
  have hp : ∀ᵐ ω ∂μ, (F (cluster ω 0)).toReal + Q (cluster ω 0) =
      (flowG L β * chiReal L β)^2 * (aReal ω * (rateAt L β ω)^2) := by
    filter_upwards [ae_finite_clusters hβ] with ω hω
    let A := (hω 0).toFinset
    have h : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    have ha : (0 : ℝ) < A.card := by
      exact_mod_cast Finset.card_pos.2 ⟨0, (show (0 : Site) ∈ (A : Set Site) from
        h ▸ mem_cluster_self ω 0)⟩
    dsimp only [F,Q,rateAt,aReal]
    rw [h, finLift_coe, finLift_coe, finLift_coe, ENNReal.toReal_div, ← add_div,
      offGain_real hβ A, attachRate, volumeMoment_one, ← chiReal_coe]
    have hv : (size (A : Set Site)).toReal = (A.card : ℝ) := by simp [size]
    rw [hv]
    exact scale_square _ ha hG hχ
  rw [he]
  change (∫⁻ ω, F (cluster ω 0) ∂μ).toReal + (∫ ω, Q (cluster ω 0) ∂μ) = _
  rw [← integral_toReal hm (ae_lt_top' hm hF), ← integral_add hi hq, integral_congr_ae hp,
    integral_const_mul, weighted_square hL hβ hmean]
  ring

private theorem log_derivative (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    (hχd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (hd : HasDerivWithinAt (derivWithin (chiReal L) (Ici 0))
      (2 * (gain L β).toReal - (lossP L β).toReal) (Ici 0) β)
    (he : (gain L β).toReal + lossQ L β =
      flowG L β ^ 2 * chiReal L β ^ 3 * ((eta1 L β).toReal + 1)) :
    DifferentiableWithinAt ℝ (flowG L) (Ici 0) β ∧
    gRate L β = 2 * (eta1 L β).toReal -
      ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hχ' : derivWithin (chiReal L) (Ici 0) β = flowG L β * chiReal L β ^ 2 := by
    rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
  have hD := hd.div (hχd.hasDerivWithinAt.pow 2) (pow_ne_zero 2 hχ.ne')
  refine ⟨hD.differentiableWithinAt, ?_⟩
  have hlog := hD.log hG.ne'
  rw [gRate, timeDeriv_eq _ β.coe_nonneg hβ']
  have hv := hlog.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)
  change derivWithin (fun t => Real.log (flowG L t)) (Ici 0) β = _ at hv
  rw [hv]
  have eg := eq_sub_of_add_eq he
  simp only [Pi.div_apply, Pi.pow_apply, hχ', eg, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end
end Z6.Auxiliary819

namespace Z6
open Auxiliary819

set_option linter.unusedVariables false in
/-- Conditional forcing identity below criticality. -/
theorem g_forcing_identity_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
      (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
      (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
    lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    gRate L β = 2 * (eta1 L β).toReal -
      ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) := by
  have hag : ∀ (ω : Auxiliary2965.Config) (x : Auxiliary2965.Site), (cluster ω x).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (Auxiliary818.boxSites n) ω) x = cluster ω x := by
    apply agree_of_box (L := L)
    intro n R x ω hm hr
    have h := ((h_box_truncation L).1 n R x ω hm).2 hr
    convert h using 2
    funext e
    classical
    unfold Auxiliary818.window
    exact if_congr (forall_congr' fun a => forall_congr' fun _ => Auxiliary818.mem_boxSites n a) rfl rfl
  have hm₂ (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : volumeMoment L b 2 < ⊤ :=
    second_moment_of_tail ((h_subcritical_uniform_integrability L hL b hb).2.1 2)
  have hfirst (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
      HasDerivWithinAt (chiReal L) (edgeMean L t (score 0)).toReal (Ici 0) t := by
    rw [← first_eq L ht]
    exact (attachment_normalization_of_inputs h_merger_generator_deriv
      h_cluster_conditioning_indep hL ht).2.1
  obtain ⟨hp,hf,hd⟩ := second_deriv L hag hm₂ hL hβ hfirst
  have hm := (h_moment_generator L hL β hβ).2.1
  have he := conditioning L hβ (fun A => h_cluster_conditioning_indep L β A 0)
  have hr := gain_real hL hβ hm hf he
  have hlog := log_derivative hβ (Auxiliary818.flowG_pos_of_normalization hβ hm)
    (hfirst β hβ).differentiableWithinAt hd hr
  exact ⟨hlog.1, hp, (eta_integral hL hβ hm).1, integrable_q hβ, hlog.2⟩

end Z6
