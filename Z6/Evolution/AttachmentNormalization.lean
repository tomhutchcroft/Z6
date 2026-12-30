module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Bridge.Sharpness

/-! # Attachment normalization and the merger pair law -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary2965

universe u

private theorem cluster_eq_iff_mem (ω : Config) (a b : Site) :
    cluster ω b = cluster ω a ↔ b ∈ cluster ω a :=
  ⟨fun h => h ▸ mem_cluster_self ω b, cluster_eq_of_mem⟩

private def clusterOutsideEquiv (ω : Config) (a : Site) :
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

private noncomputable def pairBracket (L : ℕ) (β : ℝ≥0)
    (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      size A * size B.1 * mergeRate L A B * f A B)

private theorem sum_cluster_edges (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (ω : Config) (x : Site) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
      size B.1 * mergeRate L (cluster ω x) B * f (cluster ω x) B) =
    ∑' a : cluster ω x, ∑' b : {b : Site // b ∉ cluster ω x},
      rate L a b * size (cluster ω b) * f (cluster ω x) (cluster ω b) := by
  conv_lhs =>
    enter [1, B]
    rw [mergeRate, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [tsum_comm (f := fun (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x})
    (a : cluster ω x) =>
      size B.1 * (∑' b : B.1, rate L a b) * f (cluster ω x) B)]
  refine tsum_congr fun a => ?_
  rw [← (clusterOutsideEquiv ω x).tsum_eq, tsum_sigma']
  refine tsum_congr fun B => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hB : cluster ω b = B.1 := by
    rcases B.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ b.2)).trans hu
  change _ = rate L a b * size (cluster ω b) * f (cluster ω x) (cluster ω b)
  rw [hB]
  ac_rfl

private theorem pairBracket_eq_rows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → Set Site → ℝ≥0∞) :
    pairBracket L β f =
      ∫⁻ ω, ∑' a : Site, ∑' b : Site, pairRow L f ω 0 a b ∂percolationMeasure L β := by
  classical
  unfold pairBracket rootBracket
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  simp_rw [mul_assoc (size (cluster ω 0))]
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm (size (cluster ω 0)), mul_assoc,
    ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, mul_one,
    sum_cluster_edges]
  let g (a b : Site) := rate L a b * size (cluster ω b) *
    f (cluster ω 0) (cluster ω b)
  change (∑' a : cluster ω 0, ∑' b : ↥((cluster ω 0)ᶜ), g a b) = _
  rw [tsum_subtype (cluster ω 0) (fun a => ∑' b : ↥((cluster ω 0)ᶜ), g a b)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ cluster ω 0
  · rw [Set.indicator_of_mem ha, tsum_subtype (cluster ω 0)ᶜ (g a)]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ cluster ω 0 <;> simp [pairRow, ha, hb, g]
  · simp [pairRow, ha]

private theorem exterior_cluster (ω : Config) (A : Finset Site)
    (hA : cluster ω 0 = (A : Set Site)) {b : Site} (hb : b ∉ A) :
    cluster (closeAt A ω) b = cluster ω b := by
  classical
  refine le_antisymm (cluster_mono (Auxiliary13.closeAt_le A ω) b) ?_
  have hout (c : Site) (hc : c ∈ cluster ω b) : c ∉ A := by
    intro hcA
    have hc0 : c ∈ cluster ω 0 := hA.symm ▸ hcA
    have heq := (cluster_eq_of_mem hc).symm.trans (cluster_eq_of_mem hc0)
    have : b ∈ cluster ω 0 := heq ▸ mem_cluster_self ω b
    rw [hA] at this
    exact hb this
  intro c hc
  change Relation.ReflTransGen _ b c at hc ⊢
  induction hc with
  | refl => exact .refl
  | @tail u v hbu huv ih =>
    obtain ⟨hne, hopen⟩ := huv
    refine ih.tail ⟨hne, ?_⟩
    have hu := hout u hbu
    have hv := hout v (hbu.tail ⟨hne, hopen⟩)
    unfold closeAt
    rw [ite_eq_right]
    · exact hopen
    · rintro ⟨w, hw, hw'⟩
      rcases Sym2.mem_iff.mp hw' with rfl | rfl
      · exact hu hw
      · exact hv hw

private noncomputable def exteriorRow (L : ℕ) (A : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ∑' b : {b : Site // b ∉ A}, ENNReal.ofReal (attachWeight L A b) * size (cluster ω b)

private theorem measurable_exteriorRow (L : ℕ) (A : Finset Site) :
    Measurable (exteriorRow L A) :=
  Measurable.tsum fun b => measurable_const.mul (measurable_size b)

private theorem lintegral_exteriorRow (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    (∫⁻ ω, exteriorRow L A (closeAt A ω) ∂percolationMeasure L β) = attachMoment L β A 1 := by
  classical
  have hm (b : Site) : Measurable fun ω => size (cluster (closeAt A ω) b) :=
    (measurable_size b).comp (measurable_closeAt A)
  unfold exteriorRow attachMoment
  have hm' (b : {b : Site // b ∉ A}) : Measurable fun ω : Config =>
      ENNReal.ofReal (attachWeight L A b) * size (cluster (closeAt A ω) b) :=
    (hm b).const_mul _
  rw [lintegral_tsum fun b => (hm' b).aemeasurable]
  refine tsum_congr fun b => ?_
  rw [lintegral_const_mul _ (hm b)]
  simp only [offMoment, pow_one, clusterOff_of_notMem b.2]

private theorem exteriorRow_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) :
    attachMoment L β A 1 ≤ (A.card : ℝ≥0∞) * susceptibility L β := by
  classical
  have hsize (b : Site) :
      (∫⁻ ω, size (cluster (closeAt A ω) b) ∂percolationMeasure L β) ≤ susceptibility L β := by
    calc
      _ ≤ ∫⁻ ω, size (cluster ω b) ∂percolationMeasure L β :=
        lintegral_mono fun ω => ENat.toENNReal_le.2 (Set.encard_le_encard
          (cluster_mono (Auxiliary13.closeAt_le A ω) b))
      _ = _ := by
        unfold susceptibility
        rw [← (measurePreserving_shiftConfig L β b).lintegral_comp (measurable_size b)]
        exact lintegral_congr fun ω => by simpa only [zero_add] using size_shift ω 0 b
  rw [← lintegral_exteriorRow]
  unfold exteriorRow
  have hm (b : {b : Site // b ∉ A}) : Measurable fun ω : Config =>
      ENNReal.ofReal (attachWeight L A b) * size (cluster (closeAt A ω) b) :=
    measurable_const.mul ((measurable_size b).comp (measurable_closeAt A))
  rw [lintegral_tsum fun b => (hm b).aemeasurable]
  calc
    _ ≤ ∑' b : {b : Site // b ∉ A}, ENNReal.ofReal (attachWeight L A b) *
        susceptibility L β := by
      apply tsum_le_tsum
      intro b
      change (∫⁻ ω, ENNReal.ofReal (attachWeight L A b) * size (cluster (closeAt A ω) b)
        ∂percolationMeasure L β) ≤ _
      have hb : Measurable fun ω : Config => size (cluster (closeAt A ω) (b : Site)) :=
        (measurable_size b).comp (measurable_closeAt A)
      rw [lintegral_const_mul _ hb]
      exact mul_le_mul_right (hsize b) _
    _ ≤ ∑' b : Site, ENNReal.ofReal (attachWeight L A b) * susceptibility L β := by
      exact CompleteLattice.summable.tsum_le_tsum_of_inj
        (fun b : {b : Site // b ∉ A} => (b : Site)) Subtype.val_injective
        (fun _ _ => bot_le) (fun _ => le_rfl) CompleteLattice.summable
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
      rw [Summable.tsum_finsetSum (hf := fun a _ => CompleteLattice.summable)]
      change (∑ a ∈ A, ∑' b : Site, rate L a b) = _
      simp [rate_row L _ hL]

private theorem integral_on_cluster
    (L : ℕ) (β : ℝ≥0) (A : Finset Site)
    (hcond : ∀ (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (f : Config → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω in {ω | cluster ω 0 = (A : Set Site)}, f (closeAt A ω) ∂percolationMeasure L β) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (∫⁻ ω, f (closeAt A ω) ∂percolationMeasure L β) := by
  let C : Set Config := {ω | cluster ω 0 = (A : Set Site)}
  have hC : MeasurableSet C := measurableSet_cluster_eq 0 A
  let M : MeasurableSpace Config := MeasurableSpace.comap (closeAt A) MeasurableSpace.pi
  have hM : M ≤ MeasurableSpace.pi := (measurable_closeAt A).comap_le
  have hi : ProbabilityTheory.IndepSets {s | MeasurableSet[M] s} {C} (percolationMeasure L β) := by
    rw [ProbabilityTheory.IndepSets_iff]
    intro s t hs ht
    have htc : t = C := by simpa using ht
    subst t
    obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rw [Set.inter_comm, hcond E hE, mul_comm]
  have hm : Measurable[M] (fun ω => f (closeAt A ω)) := hf.comp (comap_measurable (closeAt A))
  have H := ProbabilityTheory.lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator
    hM 1 hC hi hm
  have he : (∫⁻ ω, C.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β) =
      percolationMeasure L β C := lintegral_indicator_one hC
  rw [he, mul_comm] at H
  rw [← lintegral_indicator hC]
  have hfun : C.indicator (fun ω => f (closeAt A ω)) =
      fun ω => f (closeAt A ω) * C.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    classical
    by_cases h : ω ∈ C <;> simp [h]
  rw [hfun]
  exact H

private theorem pairBracket_first {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (f : Set Site → ℝ≥0∞) :
    pairBracket L β (fun A _ => f A) =
      ∫⁻ ω, finLift (fun A => attachMoment L β A 1) (cluster ω 0) * f (cluster ω 0)
        ∂percolationMeasure L β := by
  classical
  let F (ω : Config) (A : Set Site) :=
    (∑' a : A, ∑' b : ↥(Aᶜ), rate L a b * size (cluster ω b)) * f A
  rw [pairBracket_eq_rows hβ,
    lintegral_comp_cluster_eq_tsum hβ (fun A => finLift (fun U => attachMoment L β U 1) A * f A)]
  have hF : (fun ω : Config => ∑' a, ∑' b, pairRow L (fun A _ => f A) ω 0 a b) =
      fun ω => F ω (cluster ω 0) := by
    funext ω
    unfold F
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_right]
    let g (a b : Site) := rate L a b * size (cluster ω b) * f (cluster ω 0)
    rw [tsum_subtype (cluster ω 0) (fun a => ∑' b : ↥((cluster ω 0)ᶜ), g a b)]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ cluster ω 0
    · rw [Set.indicator_of_mem ha, tsum_subtype (cluster ω 0)ᶜ (g a)]
      exact tsum_congr fun b => by
        by_cases hb : b ∈ cluster ω 0 <;> simp [pairRow, ha, hb, g]
    · simp [pairRow, ha]
  rw [hF, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F)]
  have hm (A : Finset Site) : Measurable fun ω : Config => F ω (A : Set Site) := by
    apply Measurable.mul_const
    apply Measurable.tsum
    intro a
    apply Measurable.tsum
    intro b
    exact (measurable_size (b : Site)).const_mul _
  rw [lintegral_tsum fun A => ((hm A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable]
  refine tsum_congr fun A => ?_
  let C : Set Config := {ω | cluster ω 0 = (A : Set Site)}
  have hC : MeasurableSet C := measurableSet_cluster_eq 0 A
  rw [lintegral_indicator hC, finLift_coe]
  have heq (ω : Config) (hω : ω ∈ C) :
      F ω (A : Set Site) = exteriorRow L A (closeAt A ω) * f A := by
    unfold F exteriorRow
    congr 1
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    have hb : (b : Site) ∉ A := b.2
    rw [exterior_cluster ω A hω hb, ENNReal.tsum_mul_right]
    congr 1
    simp only [tsum_fintype, rate, attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
    exact Finset.sum_coe_sort A (fun a : Site => ENNReal.ofReal (interaction L (b - a)))
  rw [lintegral_congr_ae ((ae_restrict_mem hC).mono heq)]
  have hExt := (measurable_exteriorRow L A).mul_const (f A)
  change (∫⁻ ω in C, (fun η => exteriorRow L A η * f A) (closeAt A ω) ∂percolationMeasure L β) = _
  have hExt' : Measurable fun ω => exteriorRow L A (closeAt A ω) :=
    (measurable_exteriorRow L A).comp (measurable_closeAt A)
  rw [integral_on_cluster L β A (hcond A) _ hExt, lintegral_mul_const _ hExt',
    lintegral_exteriorRow]

private theorem finite_derivative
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
    (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (finiteChi L S) (finiteFlux L S t) (Ici 0) t := by
  classical
  let V := ULift.{u} S
  let ρ : V ≃ S := Equiv.ulift
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : DecidableEq V := order.toDecidableEq
  let J := restrictedRate L ρ
  let o : V := ρ.symm ⟨0, h0⟩
  have ho : (ρ o : Site) = 0 := by simp [o]
  have h := h_merger_generator_deriv V inferInstance inferInstance J
    (fun _ => NNReal.coe_nonneg _) (rootCard o) t ht
  simp only [← Auxiliary27.partition_eq_draft] at h
  simp_rw [← Auxiliary27.opening_sum_eq_block_generator J (rootCard o),
    @finite_opening_sum V inferInstance order o J] at h
  have hd : HasDerivWithinAt
      (fun u => ∑ η, finiteWeight J u η * rootCard o (Auxiliary27.partition η))
      (∑ η, finiteWeight J t η * ∑ a : V, ∑ b : V, cross o (Auxiliary27.components η) J a b)
      (Ici 0) t := h.hasDerivWithinAt
  apply (hd.congr_deriv ?_).congr_of_mem _ ht
  · have he := finiteFlux_eq L S ρ o ho t.toNNReal
    rw [Real.coe_toNNReal t ht] at he
    exact he.symm
  · intro u hu
    have he := finiteChi_eq L S ρ o ho u.toNNReal
    rw [Real.coe_toNNReal u hu] at he
    exact he

private theorem finiteFlux_continuous (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    Continuous (finiteFlux L S) := by
  classical
  let J := restrictedRate L (Equiv.refl S)
  let o : S := ⟨0, h0⟩
  let P (t : ℝ) : ℝ := ∑ η, finiteWeight J t η *
    ∑ a : S, ∑ b : S, cross o (Auxiliary27.components η) J a b
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro η _
    apply Continuous.mul _ continuous_const
    unfold finiteWeight
    apply continuous_finsetProd
    intro e _
    split_ifs <;> fun_prop
  have he : finiteFlux L S = P ∘ fun t : ℝ => (t.toNNReal : ℝ) := by
    funext t
    exact (finiteFlux_clamp L S t).trans (finiteFlux_eq L S (Equiv.refl S) o rfl t.toNNReal)
  rw [he]
  exact hP.comp continuous_real_toNNReal.subtype_val

private theorem lattice_derivative {L : ℕ} (hL : 1 ≤ L)
    (hfinite : ∀ n (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (finiteChi L (sites n)) (finiteFlux L (sites n) t) (Ici 0) t)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (chiReal L) (mergerRows L β).toReal (Ici 0) β := by
  obtain ⟨c, hβc, hc⟩ := exists_between hβ
  have hc' := ENNReal.coe_toNNReal hc.ne_top
  let b := c.toNNReal
  have hβb : β < b := ENNReal.coe_lt_coe.1 (hc' ▸ hβc)
  have hb : (b : ℝ≥0∞) < criticalIntensity L := hc' ▸ hc
  let G (t : ℝ) := (mergerRows L t.toNNReal).toReal
  let F (n : ℕ) := finiteFlux L (sites n)
  have hcont (n : ℕ) : Continuous (F n) := finiteFlux_continuous L (sites n) (zero_sites n)
  have hu : TendstoUniformlyOn F G atTop (Icc 0 (b : ℝ)) := flux_uniform hL hb
  have hGc : ContinuousOn G (Icc 0 (b : ℝ)) := hu.continuousOn
    (Eventually.of_forall fun n => (hcont n).continuousOn).frequently
  have hing (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) : IntervalIntegrable G volume 0 t :=
    ((hGc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hint (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) :
      (∫ u in 0..t, G u) = chiReal L t - chiReal L 0 := by
    have hlims : Tendsto (fun n => ∫ u in 0..t, F n u) atTop (𝓝 (∫ u in 0..t, G u)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hden : 0 < t + 1 := by linarith [ht.1]
      have hε' : 0 < ε / (t + 1) := div_pos hε hden
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hε'] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _)
        (hing t ht)]
      have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun u => F n u - G u) (C := ε / (t + 1)) (fun u hu' => by
          rw [uIoc_of_le ht.1] at hu'
          rw [← dist_eq_norm, dist_comm]
          exact (hn u ⟨hu'.1.le, hu'.2.trans ht.2⟩).le)
      rw [sub_zero, abs_of_nonneg ht.1] at hB
      exact hB.trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith)
    have hfin (n : ℕ) : (∫ u in 0..t, F n u) = finiteChi L (sites n) t - finiteChi L (sites n) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (fun u hu => (hfinite n u hu.1).continuousWithinAt.mono fun v hv => hv.1)
        (fun u hu => (hfinite n u hu.1.le).mono fun v hv => hu.1.le.trans hv.le)
        ((hcont n).intervalIntegrable _ _)
    have hsub : ENNReal.ofReal t < criticalIntensity L := by
      rw [← (ENNReal.ofReal_coe_nnreal (p := b))] at hb
      exact (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb
    have hlimχ : Tendsto (fun n => finiteChi L (sites n) t) atTop (𝓝 (chiReal L t)) := by
      have h := chi_limit (L := L) (β := t.toNNReal) hsub
      simpa only [Real.coe_toNNReal t ht.1] using h
    have hlim0 : Tendsto (fun n => finiteChi L (sites n) 0) atTop (𝓝 (chiReal L 0)) := by
      exact_mod_cast chi_limit (L := L) (β := 0) (zero_le.trans_lt hβ)
    simp_rw [hfin] at hlims
    exact tendsto_nhds_unique hlims (hlimχ.sub hlim0)
  have hβb' : (β : ℝ) < b := hβb
  have hnear : ContinuousOn G (Iio (b : ℝ)) := by
    have he : G ∘ (fun t : ℝ => max t 0) = G := by
      funext t
      change (mergerRows L (max t 0).toNNReal).toReal = (mergerRows L t.toNNReal).toReal
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
      · rw [max_eq_right (le_of_not_ge ht), Real.toNNReal_zero, Real.toNNReal_of_nonpos (le_of_not_ge ht)]
    rw [← he]
    exact hGc.comp (by fun_prop) (fun t ht => ⟨le_max_right _ _, max_le ht.le b.coe_nonneg⟩)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hing β ⟨β.coe_nonneg, hβb'.le⟩)
    (hnear.stronglyMeasurableAtFilter isOpen_Iio _ hβb')
    (hnear.continuousAt (Iio_mem_nhds hβb'))).add_const (chiReal L 0)
  have he (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) :
      chiReal L t = (∫ u in 0..t, G u) + chiReal L 0 := by rw [hint t ht, sub_add_cancel]
  have hevent : chiReal L =ᶠ[𝓝[Ici 0] (β : ℝ)] (fun t => (∫ u in 0..t, G u) + chiReal L 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβb')] with t ht htb
    exact he t ⟨ht, htb.le⟩
  simpa only [G, Real.toNNReal_coe] using
    hd.hasDerivWithinAt.congr_of_eventuallyEq hevent (he β ⟨β.coe_nonneg, hβb'.le⟩)

private noncomputable def contactRow (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if b ∈ cluster ω a then 0 else
    rate L a b * size (cluster ω a) * size (cluster ω b) * f (cluster ω a) (cluster ω b)

private theorem contact_measurable (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ a b, Measurable fun ω : Config => f (cluster ω a) (cluster ω b)) (a b : Site) :
    Measurable fun ω => contactRow L f ω a b := by
  classical
  exact measurable_const.ite (measurable_mem a b)
    ((((measurable_size a).const_mul _).mul (measurable_size b)).mul (hm a b))

private theorem contact_shift (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (hf : ∀ z A B, f ((· + z) '' A) ((· + z) '' B) = f A B)
    (ω : Config) (a b z : Site) :
    contactRow L f (shiftConfig z ω) (a + z) (b + z) = contactRow L f ω a b := by
  classical
  unfold contactRow
  refine if_congr (add_mem_cluster_shiftConfig_iff z ω a b) rfl ?_
  rw [size_shift, size_shift, cluster_shiftConfig, cluster_shiftConfig, hf]
  simp only [rate, add_sub_add_right_eq_sub]

private theorem pairBracket_contact {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ a b, Measurable fun ω : Config => f (cluster ω a) (cluster ω b))
    (hf : ∀ z A B, f ((· + z) '' A) ((· + z) '' B) = f A B) :
    pairBracket L β f = ∫⁻ ω, ∑' b, contactRow L f ω 0 b ∂percolationMeasure L β := by
  classical
  let q (ω : Config) (a : Site) (A : Set Site) :=
    ∑' b : Site, if b ∈ A then 0 else rate L a b * size (cluster ω b) * f A (cluster ω b)
  have hq (ω : Config) (a z : Site) (A : Set Site) :
      q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun b => ?_
    change (if b + z ∈ (· + z) '' A then 0 else _) = _
    exact if_congr ((add_left_injective z).mem_set_image) rfl (by
      change rate L (a + z) (b + z) * size (cluster (shiftConfig z ω) (b + z)) *
        f ((· + z) '' A) (cluster (shiftConfig z ω) (b + z)) = _
      rw [size_shift, cluster_shiftConfig, hf]
      simp only [rate, add_sub_add_right_eq_sub])
  rw [pairBracket_eq_rows hβ]
  have he (ω : Config) (a : Site) :
      (∑' b, pairRow L f ω 0 a b) = if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0 := by
    by_cases ha : a ∈ cluster ω 0 <;> simp [q, pairRow, ha, ite_not]
  simp_rw [he]
  rw [reroot_rows L β q (fun x a => Measurable.tsum fun b => measurable_const.ite
    (measurable_mem x b) (((measurable_size b).const_mul _).mul (hm x b))) hq]
  refine lintegral_congr fun ω => ?_
  unfold q
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ cluster ω 0
  · simp [contactRow, hb]
  · simp only [contactRow, hb, ite_false]
    ac_rfl

open Classical in
private noncomputable def finiteMark (f : Set Site → ℝ≥0∞) (A : Set Site) : ℝ≥0∞ :=
  if A.Finite then f A else 0

private theorem finiteMark_measurable (f : Set Site → ℝ≥0∞) : Measurable (finiteMark f) := by
  classical
  have he (A : Set Site) : finiteMark f A = ∑' C : Finset Site,
      ({(C : Set Site)} : Set (Set Site)).indicator (fun _ => f C) A := by
    by_cases hA : A.Finite
    · rw [tsum_eq_single hA.toFinset]
      · simp [finiteMark, hA]
      · intro C hC
        refine Set.indicator_of_notMem (fun h => hC ?_) _
        apply Finset.coe_injective
        simpa only [Set.mem_singleton_iff, Set.Finite.coe_toFinset] using h.symm
    · rw [finiteMark, ite_eq_right hA]
      have hz (C : Finset Site) :
          ({(C : Set Site)} : Set (Set Site)).indicator (fun _ => f C) A = 0 := by
        apply Set.indicator_of_notMem
        intro h
        have h' : A = (C : Set Site) := h
        exact hA (h'.symm ▸ C.finite_toSet)
      simp_rw [hz]
      simp
  simp_rw [show finiteMark f = _ from funext he]
  exact Measurable.tsum fun _ => measurable_const.indicator (measurableSet_singleton _)

private theorem pairBracket_swap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) (hf : ∀ z A, f ((· + z) '' A) = f A) :
    pairBracket L β (fun _ B => f B) = pairBracket L β (fun A _ => f A) := by
  classical
  let g := finiteMark f
  have hg (z : Site) (A : Set Site) : g ((· + z) '' A) = g A := by
    simp only [g, finiteMark, finite_image_iff (add_left_injective z).injOn, hf]
  have hmeas (a : Site) : Measurable fun ω => g (cluster ω a) :=
    (finiteMark_measurable f).comp (Bridge.measurable_cluster a)
  have he₁ : pairBracket L β (fun A _ => f A) = pairBracket L β (fun A _ => g A) := by
    simp only [pairBracket_eq_rows hβ]
    apply lintegral_congr_ae
    filter_upwards [ae_finite_clusters hβ] with ω hω
    exact tsum_congr fun a => tsum_congr fun b => by simp [pairRow, g, finiteMark, hω]
  have he₂ : pairBracket L β (fun _ B => f B) = pairBracket L β (fun _ B => g B) := by
    simp only [pairBracket_eq_rows hβ]
    apply lintegral_congr_ae
    filter_upwards [ae_finite_clusters hβ] with ω hω
    exact tsum_congr fun a => tsum_congr fun b => by simp [pairRow, g, finiteMark, hω]
  rw [he₁, he₂, pairBracket_contact hβ _ (fun _ b => hmeas b) (fun z _ B => hg z B),
    pairBracket_contact hβ _ (fun a _ => hmeas a) (fun z A _ => hg z A)]
  let C := contactRow L (fun A _ => g A)
  have hrev (ω : Config) (b : Site) :
      contactRow L (fun _ B => g B) ω 0 b = C ω b 0 := by
    unfold C contactRow
    refine if_congr ((mem_cluster_comm ω 0 b)) rfl ?_
    have hr : rate L 0 b = rate L b 0 := by
      simp [rate, Bridge.interaction_neg]
    rw [hr]
    ac_rfl
  simp_rw [hrev]
  rw [lintegral_tsum (fun b => (contact_measurable L _ (fun a _ => hmeas a) b 0).aemeasurable),
    lintegral_tsum (fun b => (contact_measurable L _ (fun a _ => hmeas a) 0 b).aemeasurable),
    ← (Equiv.neg Site).tsum_eq (fun b => ∫⁻ ω, C ω 0 b ∂percolationMeasure L β)]
  refine tsum_congr fun b => ?_
  have hm : Measurable fun ω => C ω 0 (-b) :=
    contact_measurable L _ (fun a _ => hmeas a) 0 (-b)
  change (∫⁻ ω, C ω b 0 ∂percolationMeasure L β) = ∫⁻ ω, C ω 0 (-b) ∂percolationMeasure L β
  rw [← (measurePreserving_shiftConfig L β (-b)).lintegral_comp hm]
  refine lintegral_congr fun ω => ?_
  simpa only [add_neg_cancel, zero_add] using
    (contact_shift L (fun A _ => g A) (fun z A _ => hg z A) ω b 0 (-b)).symm

private theorem mergerRows_pos {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) :
    0 < mergerRows L β := by
  classical
  let E : Set Config := {ω | cluster ω 0 = {0}}
  have hE : MeasurableSet E := measurableSet_cluster_eq 0 _
  have hp : 0 < percolationMeasure L β E := by
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hE]
    refine (Bridge.law_all_closed_pos L β).trans_le (measure_mono ?_)
    intro ω hω
    change ∀ y : Site, s(0, y) ∉ ω at hω
    change cluster (Bridge.toBondConfig ω) 0 = {0}
    apply le_antisymm _ (Set.singleton_subset_iff.2 (mem_cluster_self _ _))
    intro y hy
    change Relation.ReflTransGen _ (0 : Site) y at hy
    induction hy with
    | refl => exact Set.mem_singleton _
    | @tail u v _ huv ih =>
      obtain rfl : u = 0 := ih
      obtain ⟨hne, ho⟩ := huv
      exact (hω v ((Bridge.toBondConfig_apply ω ⟨s(0, v), Sym2.mk_isDiag_iff.not.mpr hne⟩).1 ho)).elim
  refine hp.trans_le ?_
  rw [← lintegral_indicator_one hE, mergerRows]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    change cluster ω 0 = {0} at hω
    change 1 ≤ ∑' a : Site, ∑' b : Site, pairRow L (fun _ _ => 1) ω 0 a b
    calc
      1 = ∑' b : Site, rate L 0 b := (rate_row L 0 hL).symm
      _ ≤ _ := ?_
    refine (tsum_le_tsum fun b => ?_).trans
      (le_tsum (fun a => ∑' b, pairRow L (fun _ _ => 1) ω 0 a b) 0)
    by_cases hb : b = 0
    · simp [hb, rate, interaction]
    · have hs : (1 : ℝ≥0∞) ≤ size (cluster ω b) := by
        rw [← ENat.toENNReal_one]
        exact ENat.toENNReal_le.2 (by
          rw [← Set.encard_singleton b]
          exact Set.encard_le_encard (Set.singleton_subset_iff.2 (mem_cluster_self ω b)))
      simpa [pairRow, hω, hb] using mul_le_mul_right hs (rate L 0 b)
  · simp [hω]

/-- **Attachment normalization.** Below `β_c`: `∂_β χ = ⟨∑_(B ≠ A) a b W(A,B)⟩` (finite), and
conditioning on `A` turns this bracket into `⟨a S₁(A)⟩`; hence `Ê D₁ = 1`, and the pair law `𝔼_p
F(A,B) = (Gχ²)⁻¹⟨∑_(B ≠ A) a b W(A,B) F(A,B)⟩` has both marginals `D₁ dP̂`: for every nonnegative
`f`, `⟨∑_(B ≠ A) a b W(A,B) f(A)⟩ = Gχ² Ê[D₁ f]`, and the same with `f(B)` for
translation-invariant `f`. -/
theorem attachment_normalization_of_inputs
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
    HasDerivWithinAt (chiReal L)
      (rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B)).toReal
      (Set.Ici 0) β ∧
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
      clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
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
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) := by
  classical
  have hU : pairBracket L β (fun _ _ => 1) = mergerRows L β := pairBracket_eq_rows hβ _
  have hfin := mergerRows_lt_top hL hβ
  have hpos := mergerRows_pos hL β
  have hd := lattice_derivative hL (fun n _ ht =>
    finite_derivative h_merger_generator_deriv L (sites n) (zero_sites n) ht) hβ
  have hχfin := (susceptibility_lt_top hβ).ne
  have hχ₀ : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχ : 0 < chiReal L β := by
    rw [chiReal_coe]
    exact ENNReal.toReal_pos hχ₀ hχfin
  have hχcast : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hχfin]
  have hG : 0 < flowG L β := by
    rw [flowG, hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)]
    exact div_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) (pow_pos hχ 2)
  let C := ENNReal.ofReal (flowG L β * chiReal L β)
  let D := finLift (attachRate L β 1)
  let S := finLift (fun A => attachMoment L β A 1)
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hG hχ)).ne'
  have hCfin : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) = C * susceptibility L β := by
    rw [pow_two, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le), hχcast]
  have htotal : mergerRows L β = C * susceptibility L β := by
    rw [← hscale, flowG, hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg),
      div_mul_cancel₀ _ (pow_ne_zero 2 hχ.ne'), ENNReal.ofReal_toReal hfin.ne]
  have hD (A : Set Site) : 0 ≤ D A := by
    unfold D finLift
    split_ifs with h
    · rw [attachRate, volumeMoment_one, ← chiReal_coe]
      positivity
    · exact le_rfl
  have hpoint : ∀ᵐ ω ∂percolationMeasure L β,
      S (cluster ω 0) = C * (size (cluster ω 0) * ENNReal.ofReal (D (cluster ω 0))) := by
    filter_upwards [ae_finite_clusters hβ] with ω hω
    let A := (hω 0).toFinset
    have hA : (A : Set Site) = cluster ω 0 := (hω 0).coe_toFinset
    have h0 : (0 : Site) ∈ (A : Set Site) := hA.symm ▸ mem_cluster_self ω 0
    have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0, h0⟩).ne'
    have hS := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hχfin)
      (exteriorRow_le hL β A)
    rw [← hA]
    simp only [S, D, finLift_coe, size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card),
      ← ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le), ← ENNReal.ofReal_toReal hS]
    congr 1
    rw [attachRate, volumeMoment_one, ← chiReal_coe]
    field_simp
  have hfirst (f : Set Site → ℝ≥0∞) := pairBracket_first hβ
    (fun A E hE => h_cluster_conditioning_indep L β A 0 E hE) f
  have hweighted (f : Set Site → ℝ≥0∞) :
      pairBracket L β (fun A _ => f A) =
        C * ∫⁻ ω, size (cluster ω 0) * (ENNReal.ofReal (D (cluster ω 0)) * f (cluster ω 0))
          ∂percolationMeasure L β := by
    rw [hfirst]
    trans ∫⁻ ω, C * (size (cluster ω 0) * (ENNReal.ofReal (D (cluster ω 0)) * f (cluster ω 0)))
      ∂percolationMeasure L β
    · refine lintegral_congr_ae (hpoint.mono fun ω h => ?_)
      change S (cluster ω 0) * f (cluster ω 0) = _
      rw [h]
      ac_rfl
    · exact lintegral_const_mul' C _ hCfin
  have hAvg : pairBracket L β (fun _ _ => 1) =
      clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) := by
    rw [hfirst, clusterAverage]
    apply lintegral_congr_ae
    filter_upwards [ae_finite_clusters hβ, ae_encard_cluster_ne_top hβ] with ω hω hω'
    let A := (hω 0).toFinset
    have hA : (A : Set Site) = cluster ω 0 := (hω 0).coe_toFinset
    have hn := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    rw [← hA] at hω' hn ⊢
    have hsize : (A.card : ℝ≥0∞) = size (A : Set Site) := by simp [size]
    simp only [finLift_coe, mul_one]
    rw [hsize, div_eq_mul_inv, mul_comm _ (attachMoment L β _ 1),
      mul_assoc, ENNReal.mul_inv_cancel hn hω', mul_one]
  have hN :
      (∫⁻ ω, size (cluster ω 0) * ENNReal.ofReal (D (cluster ω 0))
        ∂percolationMeasure L β) = susceptibility L β := by
    have h := hweighted (fun _ => 1)
    simp only [mul_one, hU, htotal] at h
    have hh := congrArg (fun x => C⁻¹ * x) h.symm
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hC₀ hCfin, one_mul] using hh
  have hMean : volumeBiasedReal L β D = 1 := by
    have hm := aemeasurable_comp_cluster' hβ (fun A => size A * ENNReal.ofReal (D A))
    unfold volumeBiasedReal
    have he (ω : Config) :
        (size (cluster ω 0)).toReal * D (cluster ω 0) =
          (size (cluster ω 0) * ENNReal.ofReal (D (cluster ω 0))).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hD _)]
    simp_rw [he]
    rw [integral_toReal hm (ae_lt_top' hm (hN.symm ▸ hχfin)), hN, ← chiReal_coe, div_self hχ.ne']
  have hMarginal (f : Set Site → ℝ≥0∞) :
      pairBracket L β (fun A _ => f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (D K) * f K) := by
    rw [hweighted, volumeBiased, hscale, div_eq_mul_inv]
    conv_rhs => rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel hχ₀ hχfin, mul_one]
  have hSecond (f : Set Site → ℝ≥0∞) (hf : ∀ z A, f ((· + z) '' A) = f A) :=
    (pairBracket_swap hβ f hf).trans (hMarginal f)
  rw [← hU] at hfin hd
  refine ⟨?_, ?_, ?_, hMean, ?_, ?_⟩
  · simpa only [pairBracket, mul_one] using hfin
  · simpa only [pairBracket, mul_one] using hd
  · simpa only [pairBracket, mul_one] using hAvg
  · exact hMarginal
  · exact hSecond

end Z6
