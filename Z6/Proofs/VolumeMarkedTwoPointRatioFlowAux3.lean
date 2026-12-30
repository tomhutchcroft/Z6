module

public import Z6.Proofs.VolumeMarkedTwoPointRatioFlowAux2
public import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Lattice flux of the volume-marked score

Free-box lattice flux identities for the marked score `|∑ x ∈ K, e^(ik x)|²`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary832

open Auxiliary2965 (Site Config size rate measurable_size measurable_mem)

theorem measurable_lift_set {E : Type*} [MeasurableSpace E] [Zero E] (f : Finset Site → E) :
    Measurable (finLift f) := Auxiliary52.meas_finLift f

open Auxiliary2965 (Site Config size rate measurable_size measurable_mem)

theorem mark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖fourierMark θ A‖ ≤ 1 := by
  by_cases hA : A.Finite
  · exact Auxiliary2966.norm_fourierMark_le_one θ A hA
  · simp [fourierMark, Set.encard_eq_top_iff.mpr hA]
noncomputable def rawMark (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℂ :=
  (size A).toReal * fourierMark θ A
noncomputable def markedScore (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ :=
  ‖rawMark θ A‖ ^ 2
theorem rawMark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖rawMark θ A‖ ≤ (size A).toReal := by
  rw [rawMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (mark_norm_le θ A)
theorem score_bound (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖markedScore θ A‖ ≤ (size A).toReal ^ 2 := by
  rw [markedScore, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (rawMark_norm_le θ A) _

theorem fourierMark_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    fourierMark θ ((· + z) '' A) = mFourier z θ * fourierMark θ A := by
  let e := (Equiv.addRight z).image A
  have he : ((· + z) '' A) = (Equiv.addRight z) '' A := rfl
  rw [fourierMark, he, (Equiv.addRight z).injective.encard_image,
    ← e.tsum_eq]
  change _ * (∑' x : A, mFourier (x.1 + z) θ) = _
  simp only [fourierMark, mFourier_add]
  rw [tsum_mul_right]
  ring

theorem rawMark_union (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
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
theorem gain_markedScore (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    gain (markedScore θ) A B = markedScore θ B +
      2 * (conj (rawMark θ A) * rawMark θ B).re := by
  classical
  rw [gain, ite_eq_left ⟨hA, hB⟩, markedScore, rawMark_union θ hA hB hAB, markedScore,
    markedScore]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cluster_eq_iff_mem (ω : Config) (a b : Site) :
    cluster ω b = cluster ω a ↔ b ∈ cluster ω a :=
  ⟨fun h => h ▸ mem_cluster_self ω b, cluster_eq_of_mem⟩

def outsideEquiv (ω : Config) (a : Site) :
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
theorem finite_interaction_support (L : ℕ) (a : Site) :
    (Function.support (fun b : Site => interaction L (b - a))).Finite := by
  let S := Finset.Icc ((fun _ => -(L : ℤ)) : Site) (fun _ => (L : ℤ))
  refine (S.finite_toSet.image (· + a)).subset ?_
  intro b hb
  refine ⟨b - a, (mem_sites L (b - a)).2 ?_, sub_add_cancel _ _⟩
  by_contra! h
  rw [Function.mem_support, interaction, ite_eq_right
    (fun hd => by obtain ⟨i, hi⟩ := h; exact hi.not_ge (hd.2 i))] at hb
  exact hb rfl
noncomputable def edgeTerm {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) (a b : Site) : 𝕜 :=
  open Classical in if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    (interaction L (b - a) : 𝕜) * H (cluster ω 0) (cluster ω b) else 0
theorem collapse_edges {𝕜 : Type*} [RCLike 𝕜]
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
noncomputable def clusterRow {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) : 𝕜 :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((mergeRate L (cluster ω 0) B.1).toReal : 𝕜) * H (cluster ω 0) B.1
theorem integrable_clusterRow {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (H : Set Site → Set Site → 𝕜) (hH : ∀ A B, ‖H A B‖ₑ ≤ 2 * (size A + size B) ^ 2) :
    Integrable (clusterRow L H) (percolationMeasure L β) := by
  classical
  let V (A B : Set Site) := if A.Finite ∧ B.Finite then H A B else 0
  have hm (a b : Site) : Measurable fun ω => edgeTerm L V ω a b :=
    (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite V
      (fun _ _ h => by simp [V, h]) (fun _ _ h => by simp [V, h]) 0 b)).ite
        ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const
  have hbound (ω : Config) (a b : Site) : ‖edgeTerm L V ω a b‖ₑ ≤ envelope L 2 ω a b := by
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
        (lintegral_envelope_lt_top 2 hL (volumeMoment_lt_top hβ 3))⟩
  apply hi.congr
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [(collapse_edges L V ω hfin).2]
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.2.1
  simp [V, hfin 0, ← hx, hfin x]

noncomputable def crossMark (θ : UnitAddTorus (Fin 6)) (A B : Set Site) : ℂ :=
  conj (rawMark θ A) * rawMark θ B
theorem latticeFlux_split {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
noncomputable def markWeight (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ≥0∞ :=
  size A * ENNReal.ofReal (‖fourierMark θ A‖ ^ 2)
theorem markWeight_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    markWeight θ ((· + z) '' A) = markWeight θ A := by
  have hz : ‖mFourier z θ‖ = 1 := by simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]
  rw [markWeight, fourierMark_translate, norm_mul, hz, one_mul]
  unfold markWeight size
  rw [(add_left_injective z).encard_image]

noncomputable def biasedDiag (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (fun A =>
    normalizedVolume L β A * finLift (attachRate L β 1) A * ‖fourierMark θ A‖ ^ 2)
theorem diagonal_integral {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
noncomputable def scaledMark (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A : Set Site) : ℂ :=
  ((size A).toReal / zetaReal L β : ℝ) * fourierMark θ A
noncomputable def biasedCross (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
    conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
theorem cross_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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

theorem biased_square_finite {L : ℕ} {β : ℝ≥0}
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
noncomputable def correction (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  volumeBiasedReal L β (finLift fun A =>
    (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
      ‖fourierMark θ (A : Set Site)‖ ^ 2)
theorem biasedDiag_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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
    (measurable_lift_set (attachRate L β 1)).comp (Bridge.measurable_cluster 0)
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
theorem weighted_integrable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : Set Site → ℂ) (C : ℝ)
    (hH : ∀ A, ‖H A‖ ≤ C) :
    Integrable (fun ω => (((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ) : ℂ) *
      H (cluster ω 0)) (percolationMeasure L β) := by
  let F (A : Set Site) := (((size A).toReal * normalizedVolume L β A : ℝ) : ℂ) * H A
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    apply ((measurable_lift_set (fun A => F A)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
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
theorem residual_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
noncomputable def secondMass (L : ℕ) (t : ℝ) := (volumeSecondMoment L t.toNNReal).toReal
theorem marked_ratio {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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

end Auxiliary832
end Z6
