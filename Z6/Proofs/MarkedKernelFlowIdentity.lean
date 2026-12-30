module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

import Z6.Proofs.MarkedKernelFlowIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FourierResidualEstimatesAux

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary837

open Auxiliary2965 (Site Config size rate measurable_size measurable_mem)

private theorem mark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖fourierMark θ A‖ ≤ 1 := by
  by_cases hA : A.Finite
  · exact Auxiliary2966.norm_fourierMark_le_one θ A hA
  · simp [fourierMark, Set.encard_eq_top_iff.mpr hA]
private noncomputable def rawMark (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℂ :=
  (size A).toReal * fourierMark θ A
private noncomputable def markedScore (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ :=
  ‖rawMark θ A‖ ^ 2
private theorem rawMark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖rawMark θ A‖ ≤ (size A).toReal := by
  rw [rawMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (mark_norm_le θ A)
private theorem score_bound (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖markedScore θ A‖ ≤ (size A).toReal ^ 2 := by
  rw [markedScore, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (rawMark_norm_le θ A) _

private theorem fourierMark_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    fourierMark θ ((· + z) '' A) = mFourier z θ * fourierMark θ A := by
  let e := (Equiv.addRight z).image A
  have he : ((· + z) '' A) = (Equiv.addRight z) '' A := rfl
  rw [fourierMark, he, (Equiv.addRight z).injective.encard_image,
    ← e.tsum_eq]
  change _ * (∑' x : A, mFourier (x.1 + z) θ) = _
  simp only [fourierMark, mFourier_add]
  rw [tsum_mul_right]
  ring

private theorem rawMark_union (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    rawMark θ (A ∪ B) = rawMark θ A + rawMark θ B := by
  classical
  simp only [rawMark, ← Complex.real_smul, Auxiliary2966.mass_smul_fourierMark θ _ (hA.union hB),
    Auxiliary2966.mass_smul_fourierMark θ _ hA, Auxiliary2966.mass_smul_fourierMark θ _ hB]
  let f (x : Site) := mFourier x θ
  have hSum (C : Set Site) (hC : C.Finite) :
      (∑' x : C, f x) = ∑ x ∈ hC.toFinset, f x := by
    let := hC.fintype
    rw [tsum_fintype]
    exact (hC.subtypeEquivToFinset.sum_comp (fun x => f x)).trans
      (Finset.sum_coe_sort hC.toFinset f)
  change (∑' x : ↥(A ∪ B), f x) = (∑' x : A, f x) + ∑' x : B, f x
  rw [hSum (A ∪ B) (hA.union hB), hSum A hA, hSum B hB,
    hA.toFinset_union hB (hA.union hB), Finset.sum_union]
  exact Set.Finite.disjoint_toFinset.mpr hAB
private theorem gain_markedScore (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    gain (markedScore θ) A B = markedScore θ B +
      2 * (conj (rawMark θ A) * rawMark θ B).re := by
  classical
  rw [gain, ite_eq_left ⟨hA, hB⟩, markedScore, rawMark_union θ hA hB hAB, markedScore,
    markedScore]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem cluster_eq_iff_mem (ω : Config) (a b : Site) :
    cluster ω b = cluster ω a ↔ b ∈ cluster ω a :=
  ⟨fun h => h ▸ mem_cluster_self ω b, cluster_eq_of_mem⟩

private def outsideEquiv (ω : Config) (a : Site) :
    (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω a}, B.1) ≃
      {b : Site // b ∉ cluster ω a} where
  toFun p := ⟨p.2.1, fun h => p.1.2.2 (by
    rcases p.1.2.1 with ⟨b, hb⟩
    exact hb ▸ ((cluster_eq_of_mem (hb.symm ▸ p.2.2)).symm.trans
      ((cluster_eq_iff_mem ω a p.2.1).2 h)))⟩
  invFun b := ⟨⟨cluster ω b, ⟨b, rfl⟩, fun h => b.2 ((cluster_eq_iff_mem ω a b).1 h)⟩,
    ⟨b, mem_cluster_self ω b⟩⟩
  left_inv p := by
    rcases p with ⟨⟨B, ⟨x, rfl⟩, hB⟩, ⟨b, hb⟩⟩
    apply Sigma.subtype_ext
    · exact Subtype.ext (cluster_eq_of_mem hb)
    · rfl
  right_inv _ := rfl
private theorem finite_interaction_support (L : ℕ) (a : Site) :
    (Function.support (fun b : Site => interaction L (b - a))).Finite := by
  let S := Finset.Icc ((fun _ => -(L : ℤ)) : Site) (fun _ => (L : ℤ))
  refine (S.finite_toSet.image (· + a)).subset ?_
  intro b hb
  refine ⟨b - a, (mem_sites L (b - a)).2 ?_, sub_add_cancel _ _⟩
  by_contra! h
  rw [Function.mem_support, interaction, ite_eq_right
    (fun hd => by obtain ⟨i, hi⟩ := h; exact hi.not_ge (hd.2 i))] at hb
  exact hb rfl
private noncomputable def edgeTerm {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) (a b : Site) : 𝕜 :=
  open Classical in if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    (interaction L (b - a) : 𝕜) * H (cluster ω 0) (cluster ω b) else 0
private theorem collapse_edges {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config)
    (hfin : ∀ x, (cluster ω x).Finite) :
    let A := cluster ω 0
    let G := fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} =>
      ((mergeRate L A B.1).toReal : 𝕜) * H A B.1
    Summable G ∧ (∑' a, ∑' b, edgeTerm L H ω a b) = ∑' B, G B := by
  classical
  dsimp only
  let A := cluster ω 0
  let B₀ := {B : Set Site // B ∈ clusters ω ∧ B ≠ A}
  let := (hfin 0).fintype
  let X (b : {b : Site // b ∉ A}) : 𝕜 :=
    ∑ a : A, (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1)
  have hs (a : A) :
      Summable fun b : {b : Site // b ∉ A} =>
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1) := by
    have hf := (finite_interaction_support L a.1).preimage
      (f := (Subtype.val : {b : Site // b ∉ A} → Site)) Subtype.val_injective.injOn
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun b hb => ?_
    have hn : interaction L (b.1 - a.1) = 0 := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Function.notMem_support] using hb
    rw [hn, RCLike.ofReal_zero, zero_mul]
  have hX : Summable X := summable_sum fun a _ => hs a
  let e := outsideEquiv ω 0
  have hS := hX.comp_injective e.injective
  have hB (B : B₀) : B.1.Finite := by
    obtain ⟨x, hx⟩ := B.2.1
    rw [← hx]
    exact hfin x
  have he (B : B₀) :
      (∑' b : B.1, X (e ⟨B, b⟩)) = ((mergeRate L A B.1).toReal : 𝕜) * H A B.1 := by
    let := (hB B).fintype
    have hh (b : B.1) : cluster ω b.1 = B.1 := by
      obtain ⟨x, hx⟩ := B.2.1
      exact (cluster_eq_of_mem (hx.symm ▸ b.2)).trans hx
    have hr : (mergeRate L A B.1).toReal = ∑ a : A, ∑ b : B.1, interaction L (b.1 - a.1) := by
      unfold mergeRate
      simp only [tsum_fintype]
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_sum]
        · exact Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)
        · simp
      · simp
    rw [hr]
    change (∑' b : B.1, ∑ a : A, (interaction L (b.1 - a.1) : 𝕜) *
      H A (cluster ω b.1)) = _
    simp only [tsum_fintype, hh, RCLike.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨hS.sigma.congr he, ?_⟩
  calc
    (∑' a, ∑' b, edgeTerm L H ω a b) = ∑' b, X b := by
      change _ = ∑' b : {b : Site // b ∉ A}, ∑ a : A,
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1)
      rw [Summable.tsum_finsetSum (fun a _ => hs a)]
      rw [← tsum_fintype (L := .unconditional A) (f := fun a : A => ∑' b : {b : Site // b ∉ A},
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1))]
      rw [tsum_subtype A (fun a => ∑' b : {b : Site // b ∉ A},
        (interaction L (b.1 - a) : 𝕜) * H A (cluster ω b.1))]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        change _ = ∑' b : ↥(Aᶜ), (interaction L (b.1 - a) : 𝕜) * H A (cluster ω b.1)
        rw [tsum_subtype Aᶜ (fun b => (interaction L (b - a) : 𝕜) * H A (cluster ω b))]
        exact tsum_congr fun b => by
          by_cases hb : b ∈ A
          · rw [Set.indicator_of_notMem (show b ∉ Aᶜ from not_not_intro hb)]
            simp [edgeTerm, ← show A = cluster ω 0 from rfl, hb]
          · rw [Set.indicator_of_mem (show b ∈ Aᶜ from hb)]
            simp [edgeTerm, ← show A = cluster ω 0 from rfl, ha, hb]
      · simp [edgeTerm, ← show A = cluster ω 0 from rfl, ha]
    _ = ∑' p : Σ B : B₀, B.1, X (e p) := (e.tsum_eq X).symm
    _ = ∑' B : B₀, ∑' b : B.1, X (e ⟨B, b⟩) :=
      hS.tsum_sigma' fun B => by let := (hB B).fintype; exact Summable.of_finite
    _ = _ := tsum_congr he
private noncomputable def clusterRow {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) : 𝕜 :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((mergeRate L (cluster ω 0) B.1).toReal : 𝕜) * H (cluster ω 0) B.1
private theorem integrable_clusterRow {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (H : Set Site → Set Site → 𝕜) (hH : ∀ A B, ‖H A B‖ₑ ≤ 2 * (size A + size B) ^ 2) :
    Integrable (clusterRow L H) (percolationMeasure L β) := by
  classical
  let V (A B : Set Site) := if A.Finite ∧ B.Finite then H A B else 0
  have hm (a b : Site) : Measurable fun ω => edgeTerm L V ω a b :=
    (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite V
      (fun _ _ h => by simp [V, h]) (fun _ _ h => by simp [V, h]) 0 b)).ite
        ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const
  have hbound (ω : Config) (a b : Site) : ‖edgeTerm L V ω a b‖ₑ ≤ envelope L ω a b := by
    rw [edgeTerm]
    split_ifs with h
    · have hV : ‖V (cluster ω 0) (cluster ω b)‖ₑ ≤
          2 * (size (cluster ω 0) + size (cluster ω b)) ^ 2 := by
        unfold V
        split_ifs <;> first | exact hH _ _ | simp
      have hj := Bridge.interaction_nonneg L (b - a)
      rw [eNorm_mul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hj,
        envelope, ite_eq_left h.1]
      exact mul_le_mul_right hV _
    · simp
  have hi : Integrable (fun ω => ∑' a : Site, ∑' b : Site, edgeTerm L V ω a b)
      (percolationMeasure L β) :=
    ⟨(Measurable.tsum fun a => Measurable.tsum (hm a)).aestronglyMeasurable,
      (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a =>
        eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum (hbound ω a)))).trans_lt
        (lintegral_envelope_lt_top hL (volumeMoment_lt_top hβ 3))⟩
  apply hi.congr
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [(collapse_edges L V ω hfin).2]
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.2.1
  simp [V, hfin 0, ← hx, hfin x]

private noncomputable def crossMark (θ : UnitAddTorus (Fin 6)) (A B : Set Site) : ℂ :=
  conj (rawMark θ A) * rawMark θ B
private theorem latticeFlux_split {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    latticeFlux L (markedScore θ) β =
      (∫ ω, clusterRow L (fun _ => markedScore θ) ω ∂percolationMeasure L β) +
        2 * (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β).re := by
  classical
  have hd := integrable_clusterRow hL hβ (fun _ => markedScore θ) (fun A B => by
    have he : ‖markedScore θ B‖ₑ ≤ size B ^ 2 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (score_bound θ B)).trans (by
        rw [← ENNReal.toReal_pow]; exact ENNReal.ofReal_toReal_le)
    exact he.trans ((pow_le_pow_left' (le_add_left le_rfl) _).trans (by rw [two_mul]; exact le_add_right le_rfl)))
  have hc := integrable_clusterRow hL hβ (crossMark θ) (fun A B => by
    have he (C : Set Site) : ‖rawMark θ C‖ₑ ≤ size C := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (rawMark_norm_le θ C)).trans ENNReal.ofReal_toReal_le
    rw [crossMark, eNorm_mul, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
    calc
      _ ≤ size A * size B := mul_le_mul' (he A) (he B)
      _ ≤ (size A + size B) ^ 2 := by rw [pow_two]; gcongr <;> simp
      _ ≤ _ := by rw [two_mul]; exact le_add_right le_rfl)
  have hcr : Integrable (fun ω => (clusterRow L (crossMark θ) ω).re) (percolationMeasure L β) :=
    Complex.reCLM.integrable_comp hc
  have hre : (∫ ω, (clusterRow L (crossMark θ) ω).re ∂percolationMeasure L β) =
      (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β).re := integral_re hc
  rw [latticeFlux, Real.toNNReal_coe, ← hre, ← integral_const_mul, ← integral_add hd (hcr.const_mul _)]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  have he (a b : Site) : row L (markedScore θ) ω a b = edgeTerm L (gain (markedScore θ)) ω a b := by
    simp only [row, edgeTerm, RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [he]
  rw [(collapse_edges L (gain (markedScore θ)) ω hfin).2]
  let A := cluster ω 0
  let B₀ := {B : Set Site // B ∈ clusters ω ∧ B ≠ A}
  let d (B : B₀) := (mergeRate L A B.1).toReal * markedScore θ B.1
  let c (B : B₀) := ((mergeRate L A B.1).toReal : ℂ) * crossMark θ A B.1
  have hds : Summable d := (collapse_edges L (fun _ => markedScore θ) ω hfin).1
  have hcs : Summable c := (collapse_edges L (crossMark θ) ω hfin).1
  have hrs : Summable fun B => (c B).re := Complex.reCLM.summable hcs
  change _ = (∑' B, d B) + 2 * (∑' B, c B).re
  rw [Complex.re_tsum hcs, ← tsum_mul_left, ← hds.tsum_add (hrs.mul_left 2)]
  refine tsum_congr fun B => ?_
  have hdB : Disjoint A B.1 := by
    obtain ⟨y, hy⟩ := B.2.1
    refine Set.disjoint_left.2 fun x hx hx' => B.2.2 ?_
    exact hy.symm.trans ((cluster_eq_of_mem (hy.symm ▸ hx')).symm.trans (cluster_eq_of_mem hx))
  have hfB : B.1.Finite := by obtain ⟨y, hy⟩ := B.2.1; rw [← hy]; exact hfin y
  rw [gain_markedScore θ (hfin 0) hfB hdB]
  simp only [d, c, crossMark, Complex.re_ofReal_mul, RCLike.ofReal_real_eq_id, id_eq]
  ring
private noncomputable def markWeight (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ≥0∞ :=
  size A * ENNReal.ofReal (‖fourierMark θ A‖ ^ 2)
private theorem markWeight_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    markWeight θ ((· + z) '' A) = markWeight θ A := by
  have hz : ‖mFourier z θ‖ = 1 := by simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]
  rw [markWeight, fourierMark_translate, norm_mul, hz, one_mul]
  unfold markWeight size
  rw [(add_left_injective z).encard_image]

private noncomputable def biasedDiag (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (fun A =>
    normalizedVolume L β A * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2)
private theorem diagonal_integral {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hD : 0 ≤ flowG L β * chiReal L β ^ 2) (hD1 : ∀ A, 0 ≤ finLift (attachRate L β 1) A)
    (hpair : rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          size A * size B.1 * mergeRate L A B.1 * markWeight θ B.1) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
        volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * markWeight θ A)) :
    (∫ ω, clusterRow L (fun _ => markedScore θ) ω ∂percolationMeasure L β) =
      flowG L β * chiReal L β ^ 2 * zetaReal L β * biasedDiag L β θ := by
  let P (A B : Set Site) := size B * mergeRate L A B * markWeight θ B
  let U (ω : Config) := ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, P (cluster ω 0) B.1
  have hm : AEMeasurable U (percolationMeasure L β) := Auxiliary45.aemeasurable_pair_row hβ P
  have he : ∀ᵐ ω ∂percolationMeasure L β,
      U ω ≠ ⊤ ∧ clusterRow L (fun _ => markedScore θ) ω = (U ω).toReal := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
    let A := cluster ω 0
    have hP (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) : P A B.1 ≠ ⊤ := by
      obtain ⟨y, hy⟩ := B.2.1
      have hB : size B.1 ≠ ⊤ := by
        rw [← hy]
        exact (ENat.toENNReal_lt_top.2 (Set.encard_lt_top_iff.mpr (hfin y))).ne
      have hW : mergeRate L A B.1 ≠ ⊤ := by
        obtain ⟨S, hS⟩ := (hfin 0).exists_finset_coe
        have hW : mergeRate L (S : Set Site) B.1 < ⊤ :=
          (Auxiliary243.mergeRate_le_card hL S B.1).trans_lt (by simp)
        simpa only [hS] using hW.ne
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hW)
        (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
    have ht (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) :
        (P A B.1).toReal = (mergeRate L A B.1).toReal * markedScore θ B.1 := by
      simp only [P, markWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        markedScore, rawMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      ring
    have hs : Summable fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} => (P A B.1).toReal :=
      (collapse_edges L (fun _ => markedScore θ) ω hfin).1.congr fun B => (ht B).symm
    refine ⟨?_, ?_⟩
    · change (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, P A B.1) ≠ ⊤
      have hc (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) :
          ((P A B.1).toNNReal : ℝ≥0∞) = P A B.1 := ENNReal.coe_toNNReal (hP B)
      rw [← tsum_congr hc]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs)
    · dsimp only [clusterRow, U]
      rw [ENNReal.tsum_toReal_eq hP]
      exact tsum_congr fun B => (ht B).symm
  rw [integral_congr_ae (he.mono fun _ h => h.2),
    integral_toReal hm (he.mono fun _ h => h.1.lt_top)]
  change (∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    (size B.1 * mergeRate L (cluster ω 0) B.1) * markWeight θ B.1 ∂percolationMeasure L β).toReal = _
  rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun _ B => markWeight θ B), hpair,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hD]
  let f (A : Set Site) := (size A).toReal * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2
  have hweight (A : Set Site) : ENNReal.ofReal (finLift (attachRate L β 1) A) * markWeight θ A =
      ENNReal.ofReal (f A) := by
    unfold markWeight f
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hD1 A)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    by_cases hA : size A = ⊤
    · have hz : fourierMark θ A = 0 := by simp [fourierMark, ← show size A = (A.encard : ℝ≥0∞) from rfl, hA]
      simp [hz]
    · rw [ENNReal.ofReal_toReal hA]
      ac_rfl
  simp_rw [hweight, ← Auxiliary49.volumeBiasedReal_eq_toReal hβ f
    (fun A => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hD1 A)) (sq_nonneg _))]
  have hz : zetaReal L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))).ne'
  have hfac (A : Set Site) : f A = zetaReal L β *
      (normalizedVolume L β A * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2) := by
    unfold f normalizedVolume size
    field_simp
  simp only [volumeBiasedReal, biasedDiag, hfac]
  simp_rw [mul_left_comm ((size _).toReal) (zetaReal L β), integral_const_mul]
  ring
private noncomputable def scaledMark (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A : Set Site) : ℂ :=
  ((size A).toReal / zetaReal L β : ℝ) * fourierMark θ A
private noncomputable def biasedCross (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
    conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
private theorem cross_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β) =
      (zetaReal L β : ℂ) * rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          Auxiliary45.pairTerm L (scaledMark L β θ) (fourierMark θ) A B.1) := by
  classical
  rw [Auxiliary45.rootBracketComplex_pairTerm_eq_row hβ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [clusterRow, ← tsum_mul_left]
  refine tsum_congr fun B => ?_
  have hfB : B.1.Finite := by obtain ⟨x, hx⟩ := B.2.1; rw [← hx]; exact hfin x
  have hζ : (zetaReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))).ne'
  simp only [Auxiliary45.pairKernelTerm, ite_eq_left (show (cluster ω 0).Finite ∧ B.1.Finite from ⟨hfin 0, hfB⟩), crossMark, scaledMark, rawMark,
    Complex.ofReal_div, map_mul, map_div₀, Complex.conj_ofReal]
  have halg (w a b x y z : ℂ) (hz : z ≠ 0) :
      w * ((a * x) * (b * y)) = z * (b * (w * ((a / z * x) * y))) := by field_simp
  exact halg _ _ _ _ _ _ hζ

private theorem biased_square_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℂ) (C : ℝ≥0∞)
    (hC : C < ⊤) (k : ℕ) (hf : ∀ A, ‖f A‖ₑ ≤ C * size A ^ k) :
    volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  unfold volumeBiased
  refine ENNReal.div_lt_top (ne_of_lt ?_) (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  calc
    _ ≤ ∫⁻ ω, C ^ 2 * size (cluster ω 0) ^ (2 * k + 1) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      let a := size (cluster ω 0)
      calc
        _ ≤ a * (C * a ^ k) ^ 2 := mul_le_mul_right (pow_le_pow_left' (hf _) _) _
        _ = C ^ 2 * a ^ (2 * k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ a]; ac_rfl
    _ < ⊤ := by
      rw [lintegral_const_mul _ ((measurable_size 0).pow_const _)]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (volumeMoment_lt_top hβ _)
private noncomputable def correction (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (finLift fun A =>
    (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
      ‖fourierMark θ (A : Set Site)‖ ^ 2)
private theorem biasedDiag_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (C : ℝ)
    (hD : ∀ A, 0 ≤ finLift (attachRate L β 1) A ∧ finLift (attachRate L β 1) A ≤ C)
    (hW : Integrable (fun ω => (size (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β)) :
    biasedDiag L β θ = correction L β θ +
      volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let D := finLift (attachRate L β 1)
  let W (ω : Config) := (size (cluster ω 0)).toReal *
    (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2)
  have hm : Measurable fun ω : Config => D (cluster ω 0) :=
    (Auxiliary875.measurable_lift_set (attachRate L β 1)).comp (Bridge.measurable_cluster 0)
  have hi := hW.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun ω =>
    by simpa only [D, Real.norm_of_nonneg (hD (cluster ω 0)).1] using (hD (cluster ω 0)).2)
  have he (ω : Config) : (size (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) * D (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2) =
      W ω * D (cluster ω 0) := by unfold W; ring
  have hc : ∀ᵐ ω ∂percolationMeasure L β,
      (size (cluster ω 0)).toReal * finLift (fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) * ‖fourierMark θ (A : Set Site)‖ ^ 2)
          (cluster ω 0) = W ω * D (cluster ω 0) - W ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [W, D, ← hA, finLift_coe, normalizedVolume, size, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    ring
  unfold biasedDiag correction volumeBiasedReal
  rw [integral_congr_ae (Eventually.of_forall he), integral_congr_ae hc, integral_sub hi hW]
  change _ = _ / _ + (∫ ω, W ω ∂percolationMeasure L β) / _
  ring
private theorem weighted_integrable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : Set Site → ℂ) (C : ℝ)
    (hH : ∀ A, ‖H A‖ ≤ C) :
    Integrable (fun ω => (((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ) : ℂ) *
      H (cluster ω 0)) (percolationMeasure L β) := by
  let F (A : Set Site) := (((size A).toReal * normalizedVolume L β A : ℝ) : ℂ) * H A
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    apply ((Auxiliary875.measurable_lift_set (fun A => F A)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [← hA, finLift_coe, Function.comp_apply]
  have hI := integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const 2).aemeasurable
    (volumeMoment_lt_top hβ 2).ne
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  refine ((hI.div_const (zetaReal L β)).mul_const C).mono' hm (ae_of_all _ fun ω => ?_)
  change ‖F (cluster ω 0)‖ ≤ _
  dsimp only [F, normalizedVolume]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.toReal_pow]
  change (size (cluster ω 0)).toReal * ((size (cluster ω 0)).toReal / zetaReal L β) * _ ≤ _
  rw [mul_div_assoc', ← pow_two]
  exact mul_le_mul_of_nonneg_left (hH _) (by positivity)
private theorem residual_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
      conj (fourierMark θ A) * markResidual L β θ A)).re =
      (biasedCross L β θ).re - (markRayleigh L β θ).re *
        volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let r := markRayleigh L β θ
  let W (ω : Config) : ℂ := ((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ)
  let U (ω : Config) := W ω * (conj (X (cluster ω 0)) * T (cluster ω 0))
  let V (ω : Config) := W ω * (conj (X (cluster ω 0)) * X (cluster ω 0))
  have hu : Integrable U (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * T A) (flowG L β)⁻¹ fun A => by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mark_norm_le θ A)).trans
        (Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A)
  have hv : Integrable V (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * X A) 1 fun A => by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mark_norm_le θ A, norm_nonneg (X A)]
  have he (ω : Config) : (↑(size (cluster ω 0)).toReal : ℂ) *
      (((size (cluster ω 0)).toReal / zetaReal L β : ℝ) * conj (X (cluster ω 0)) *
        markResidual L β θ (cluster ω 0)) = U ω - r * V ω := by
    simp only [U, V, W, r, T, X, markResidual, size, normalizedVolume, Complex.ofReal_mul]
    ring
  have hV : (∫ ω, V ω ∂percolationMeasure L β) / (chiReal L β : ℂ) =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) := by
    rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [V, W, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hU : (∫ ω, U ω ∂percolationMeasure L β) / (chiReal L β : ℂ) = biasedCross L β θ := by
    unfold biasedCross volumeBiasedComplex
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [U, W, T, X, size, normalizedVolume, Complex.ofReal_mul]
    ring
  unfold volumeBiasedComplex
  rw [integral_congr_ae (Eventually.of_forall he), integral_sub hu (hv.const_mul r),
    integral_const_mul, sub_div, mul_div_assoc, hU, hV, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
private noncomputable def secondMass (L : ℕ) (t : ℝ) := (volumeSecondMoment L t.toNNReal).toReal
private theorem marked_ratio {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hmark : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ)) :
    (markedKernelHat L β θ).re = latticeScore L (markedScore θ) β / secondMass L β := by
  rw [hmark, Complex.ofReal_re, secondMass, Real.toNNReal_coe, volumeSecondMoment_toReal_eq hβ,
    latticeScore, Real.toNNReal_coe, volumeBiasedReal]
  simp only [normalizedVolume, markedScore, rawMark, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_pow, size]
  conv_lhs =>
    enter [1, 2, ω]
    rw [show ∀ a z x : ℝ, a * (a / z * x) = (a ^ 2 * x) / z from
      fun a z x => by rw [div_mul_eq_mul_div, mul_div_assoc', pow_two, mul_assoc]]
  rw [integral_div, div_div, mul_comm (zetaReal L β)]

end Auxiliary837

open Auxiliary837
open Auxiliary2965 (Site Config size)
universe u

theorem marked_kernel_flow_identity_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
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
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_mark_residual_and_kernel_identities : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
    let X := fourierMark θ
    let N := markResidual L β θ
    let μ := percolationMeasure L β
    Integrable (fun ω => (card (cluster ω 0) : ℂ) * (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
    volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
    markVariance L β 0 = eta1 L β ∧
    Integrable (fun ω => card (cluster ω 0) *
      (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
    markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
    Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
    Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
    Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
    (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1)
    (h_box_truncation : ∀ L : ℕ,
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
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (((A.encard : ℝ≥0∞).toReal : ℂ) *
                ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                ((mergeRate L A B).toReal : ℂ)) *
              (conj (f A) * g B)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ ∧
      timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ ht _ θ Q b c
  have ⟨_, _⟩ := And.intro hc₀ hc₀1
  have hβ0 : 0 < (β : ℝ) := by
    by_contra! h
    have hz : (β : ℝ) = 0 := le_antisymm h β.coe_nonneg
    rw [hz, flowTime, show chiReal L 0 = 1 by
      simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero],
      Real.log_one, entryS0] at ht
    nlinarith [one_le_entryR hL]
  obtain ⟨upper, hub, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨_, hmean, _, hsecond, hv, _⟩ := h_moment_generator L hL β hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hD1 := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  let D := flowG L β * chiReal L β ^ 2
  let S := flowG L β * chiReal L β
  have hD : 0 < D := mul_pos hG (sq_pos_of_pos hχ)
  have hS : 0 < S := mul_pos hG hχ
  let hmark := h_mark_residual_and_kernel_identities L hL β hβ θ
  have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hβ')
  have hpos : Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds hβ0
  have hQ : Q =ᶠ[𝓝 (β : ℝ)] fun t => latticeScore L (markedScore θ) t / secondMass L t := by
    filter_upwards [hnear, hpos] with t ht' ht0
    exact (marked_ratio ht' θ (h_mark_residual_and_kernel_identities L hL t.toNNReal ht' θ).2.2.2.2.1).trans
      (by simp [Real.coe_toNNReal t ht0])
  have hQβ := hQ.eq_of_nhds
  have hW : Q β = volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    simpa only [Q, Real.toNNReal_coe, Complex.ofReal_re] using congrArg Complex.re hmark.2.2.2.2.1
  have hloc (n : ℕ) (ω : Config) (x : Site) (hx : Localized n ω x) :=
    window_localized (L := L) (n := n) (fun m R y η hmargin hins => by
      classical
      have he : window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) η =
          fun e => if ∀ a ∈ e.1, ∀ i, |a i| ≤ (m : ℤ) then η e else false := by
        funext e
        simp only [window, mem_sites]
      rw [he]
      exact ((h_box_truncation L).1 m R y η hmargin).2 hins) ω x hx
  have hn := box_to_lattice hL
    (fun n t ht' => finite_derivative h_merger_generator_deriv L _ ((mem_sites _ 0).2 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity))
      (markedScore θ) ht') hloc (score_bound θ) hβ0 (ENNReal.coe_lt_coe.mp hub) hu
      (cube_finite_of_ui ((h_subcritical_uniform_integrability L hL upper hu).2.1 3))
  have hg2 := biased_square_finite hβ (fourierMark θ) 1 (by simp) 0 (fun A => by
    rw [pow_zero, mul_one, ← ofReal_norm]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (mark_norm_le θ A))
  have hf2 := biased_square_finite hβ (scaledMark L β θ) (ENNReal.ofReal (zetaReal L β)⁻¹)
    ENNReal.ofReal_lt_top 1 (fun A => by
      rw [← ofReal_norm, scaledMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (mark_norm_le θ A))).trans ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), pow_one]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _)
  have hf (x : Site) (A : Set Site) : scaledMark L β θ ((· + x) '' A) =
      mFourier x θ * scaledMark L β θ A := by
    simp only [scaledMark, fourierMark_translate, size, (add_left_injective x).encard_image]
    ring
  have hpair := (h_contactOperator_self_adjoint L hL β hβ θ (scaledMark L β θ)
    (fourierMark θ) hf (fourierMark_translate θ) hf2 hg2).2
  have hB : volumeBiasedComplex L β (fun _ A =>
      conj (scaledMark L β θ A) * contactOperator L β (fourierMark θ) A) = biasedCross L β θ := by
    simp only [biasedCross, scaledMark, map_mul, Complex.conj_ofReal]
  rw [hB] at hpair
  change biasedCross L β θ = (D : ℂ)⁻¹ * _ at hpair
  have hcross : (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β) =
      ((D * zetaReal L β : ℝ) : ℂ) * biasedCross L β θ := by
    simp only [cross_integral hβ, Auxiliary45.pairTerm_eq, hpair, Complex.ofReal_mul]
    rw [mul_assoc, mul_left_comm (D : ℂ), ← mul_assoc (D : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hD.ne'), one_mul]
  have hmval : secondMass L β = chiReal L β * zetaReal L β := by
    simpa only [secondMass, Real.toNNReal_coe] using volumeSecondMoment_toReal_eq hβ
  have hm0 : 0 < secondMass L β := hmval ▸ mul_pos hχ hζ
  have hb : b θ = (biasedCross L β θ).re := by simp only [b, biasedCross, Complex.ofReal_div, size]
  have hc : c θ = correction L β θ := rfl
  have hprod : D * zetaReal L β = secondMass L β * S := by rw [hmval]; dsimp [D, S]; ring
  have hn' : HasDerivAt (latticeScore L (markedScore θ))
      (secondMass L β * S * (Q β + c θ + 2 * b θ)) β := hn.congr_deriv (by
    rw [latticeFlux_split hL hβ, diagonal_integral hL hβ θ hD.le (fun A => (hD1 A).1)
      (hsecond (markWeight θ) (markWeight_translate θ)), hcross, Complex.re_ofReal_mul,
      biasedDiag_eq hβ θ _ hD1 hmark.2.2.2.1, ← hW, hprod, hb, hc]
    ring)
  have hchi := (Auxiliary2966.chi_derivative hS.ne').hasDerivAt hpos
  have hlog' := hv.hasDerivWithinAt.congr_deriv
    (show _ = vRate L β * S by rw [vRate, timeDeriv_eq _ β.coe_nonneg hβ', div_mul_cancel₀ _ hS.ne'])
  have hV := (hlog'.hasDerivAt hpos).exp
  rw [Real.exp_log (flowV_pos hβ')] at hV
  have hV' := hV.congr_of_eventuallyEq (hnear.mono fun t ht' => (Real.exp_log (flowV_pos ht')).symm)
  have hm := (hV'.mul (hchi.fun_pow 3)).congr_of_eventuallyEq (hnear.mono fun t ht' =>
    show secondMass L t = flowV L t * chiReal L t ^ 3 by
      unfold secondMass flowV zetaReal
      field_simp [(chiReal_pos ht').ne'])
  have hm' : HasDerivAt (secondMass L) (secondMass L β * ((3 + vRate L β) * S)) β := by
    apply hm.congr_deriv
    rw [show secondMass L β = flowV L β * chiReal L β ^ 3 from
      (by unfold secondMass flowV zetaReal; field_simp [hχ.ne'])]
    ring
  have hq := (hn'.fun_div hm' hm0.ne').congr_of_eventuallyEq hQ
  have hflow : timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ := by
    rw [timeDeriv_eq Q β.coe_nonneg hβ', derivWithin_of_mem_nhds hpos, hq.deriv,
      (div_eq_iff hm0.ne').mp hQβ.symm]
    change _ / S = _
    field_simp [hS.ne', hm0.ne']
    ring
  refine ⟨hq.differentiableAt, ?_, hflow⟩
  have hr := residual_eq hL hβ θ
  simp only [Complex.ofReal_div, size] at hr
  rw [hflow, hr, ← hW, hb]
  ring

end Z6
