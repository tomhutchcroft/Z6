module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm

/-! # Fixed-set Fourier attachment derivative -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary78

private abbrev Site := Fin 6 → ℤ

private theorem row_le (L : ℕ) (b : ℝ≥0) (U : Finset Site) (x : Site) :
    (∑' z, twoPointOff L b U x z) ≤ susceptibility L b := by
  rw [← Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
  by_cases hx : x ∈ U
  · rw [offMoment_of_mem L b hx one_ne_zero]
    exact zero_le
  · exact Auxiliary49.offMoment_one_le_susceptibility L b U x hx

private theorem mark_bound (θ : UnitAddTorus (Fin 6)) (z : Site) (r : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) * mFourier z θ‖ ≤ r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (Auxiliary23.norm_mFourier_apply_le θ z)

private theorem marked_row {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (U : Finset Site) (x : Site) :
    Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ) ∧
    ‖∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ‖ ≤
      (susceptibility L b).toReal := by
  have h := row_le L b U x
  have hf := (h.trans_lt (susceptibility_lt_top hb)).ne
  have hs := ENNReal.summable_toReal hf
  have hnorm := fun z => mark_bound θ z (twoPointOff L b U x z).toReal ENNReal.toReal_nonneg
  refine ⟨hs.of_norm_bounded hnorm, ?_⟩
  have hs' := (hs.of_norm_bounded hnorm).norm
  refine (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum hnorm hs).trans ?_)
  rw [← ENNReal.tsum_toReal_eq (fun z => (show twoPointOff L b U x z ≠ ⊤ from measure_ne_top _ _))]
  exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne h

private theorem weight_summable (L : ℕ) (A : Finset Site) : Summable (attachWeight L A) := by
  classical
  unfold attachWeight
  exact summable_sum fun a _ => (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

private theorem attachment_summable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A U : Finset (Fin 6 → ℤ)) :
    (∀ x : Site, Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
    Summable (fun x : Site => (attachWeight L A x : ℂ) *
      ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ) := by
  refine ⟨fun x => (marked_row hb θ U x).1, ?_⟩
  apply ((weight_summable L A).mul_right (susceptibility L b).toReal).of_norm_bounded
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (attachWeight_nonneg L A x)]
  exact mul_le_mul_of_nonneg_left (marked_row hb θ U x).2 (attachWeight_nonneg L A x)

private noncomputable abbrev row (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (U : Finset Site) (x : Site) : ℂ :=
  ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ

private noncomputable abbrev attach (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A U : Finset Site) : ℂ :=
  ∑' x, (attachWeight L A x : ℂ) * row L b θ U x

private theorem tau_le (L : ℕ) (b : ℝ≥0) {A U : Finset Site} (h : A ⊆ U) (x z : Site) :
    twoPointOff L b U x z ≤ twoPointOff L b A x z := by
  apply measure_mono
  rintro ω ⟨hx, hz⟩
  refine ⟨fun ha => hx (h ha), (isUpperSet_connection x z) ?_ hz⟩
  intro e
  classical
  by_cases he : ∃ a ∈ A, a ∈ e.1
  · obtain ⟨a, ha, hae⟩ := he
    have hU : ∃ a ∈ U, a ∈ e.1 := ⟨a, h ha, hae⟩
    simp [closeAt, hU]
  · simp only [closeAt, he, ite_false]
    split_ifs <;> simp

private theorem row_loss {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {A U : Finset Site} (h : A ⊆ U) (x : Site) :
    ‖row L b θ A x - row L b θ U x‖ ≤
      (offMoment L b A 1 x).toReal - (offMoment L b U 1 x).toReal := by
  let p := fun (V : Finset Site) z => (twoPointOff L b V x z).toReal
  have hs (V : Finset Site) : Summable (p V) :=
    ENNReal.summable_toReal ((row_le L b V x).trans_lt (susceptibility_lt_top hb)).ne
  have hm (V : Finset Site) : (offMoment L b V 1 x).toReal = ∑' z, p V z := by
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ENNReal.tsum_toReal_eq]
    exact fun _ => measure_ne_top _ _
  have hd (z : Site) : 0 ≤ p A z - p U z :=
    sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (tau_le L b h x z))
  have hbound (z : Site) :
      ‖(p A z : ℂ) * mFourier z θ - (p U z : ℂ) * mFourier z θ‖ ≤ p A z - p U z := by
    rw [← sub_mul, ← Complex.ofReal_sub]
    exact mark_bound θ z _ (hd z)
  unfold row
  rw [← (marked_row hb θ A x).1.tsum_sub (marked_row hb θ U x).1, hm, hm,
    ← (hs A).tsum_sub (hs U)]
  have hs' := ((hs A).sub (hs U)).of_norm_bounded hbound
  exact (norm_tsum_le_tsum_norm hs'.norm).trans (hs'.norm.tsum_le_tsum hbound ((hs A).sub (hs U)))

private theorem attach_loss {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A C : Finset Site)
    (hs : Summable (fun x => attachWeight L A x *
      ((offMoment L b A 1 x).toReal - (offMoment L b (A ∪ C) 1 x).toReal))) :
    ‖attach L b θ A A - attach L b θ A (A ∪ C)‖ ≤
      ∑' x, attachWeight L A x *
        ((offMoment L b A 1 x).toReal - (offMoment L b (A ∪ C) 1 x).toReal) := by
  have hbound (x : Site) :
      ‖(attachWeight L A x : ℂ) * row L b θ A x -
        (attachWeight L A x : ℂ) * row L b θ (A ∪ C) x‖ ≤ attachWeight L A x *
          ((offMoment L b A 1 x).toReal - (offMoment L b (A ∪ C) 1 x).toReal) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (attachWeight_nonneg L A x)]
    exact mul_le_mul_of_nonneg_left (row_loss hb θ Finset.subset_union_left x)
      (attachWeight_nonneg L A x)
  unfold attach
  rw [← (attachment_summable hb θ A A).2.tsum_sub (attachment_summable hb θ A (A ∪ C)).2]
  have hs' := hs.of_norm_bounded hbound
  exact (norm_tsum_le_tsum_norm hs'.norm).trans (hs'.norm.tsum_le_tsum hbound hs)

private theorem merger {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {A C : Finset Site} (h : Disjoint A C) (α : ℂ) :
    let F := fun V : Finset Site => ∑ x ∈ V, mFourier x θ
    let s := fun V => attach L b θ V V
    let loss := fun V W => s V - attach L b θ V (V ∪ W)
    let n := fun V => s V - α * F V
    n (A ∪ C) = n A + n C - loss A C - loss C A := by
  have hadd (U : Finset Site) : attach L b θ (A ∪ C) U = attach L b θ A U + attach L b θ C U := by
    unfold attach
    rw [← (attachment_summable hb θ A U).2.tsum_add (attachment_summable hb θ C U).2]
    apply tsum_congr
    intro x
    simp only [attachWeight, Finset.sum_union h, Complex.ofReal_add, add_mul]
  dsimp only
  rw [hadd, Finset.sum_union h, Finset.union_comm C A]
  ring

private theorem weight_total {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) :
    ∑' x, attachWeight L A x = (A.card : ℝ) := by
  have hr (a : Site) : ∑' x : Site, interaction L (x - a) = 1 := by
    calc
      _ = ∑' x, interaction L x := (Equiv.subRight a).tsum_eq _
      _ = 1 := by rw [Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL]
  unfold attachWeight
  have hs (a : Site) : Summable (fun x : Site => interaction L (x - a)) :=
    (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  rw [Summable.tsum_finsetSum (fun a _ => hs a)]
  simp [hr]

private theorem attach_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A U : Finset Site) :
    ‖attach L b θ A U‖ ≤ (A.card : ℝ) * (susceptibility L b).toReal := by
  have hs := (attachment_summable hb θ A U).2
  have hw := (weight_summable L A).mul_right (susceptibility L b).toReal
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' x, attachWeight L A x * (susceptibility L b).toReal := by
      refine hs.norm.tsum_le_tsum (fun x => ?_) hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (attachWeight_nonneg L A x)]
      exact mul_le_mul_of_nonneg_left (marked_row hb θ U x).2 (attachWeight_nonneg L A x)
    _ = _ := by rw [tsum_mul_right, weight_total hL]

private theorem root_integrable {R : Type*} [NormedAddCommGroup R] [MeasurableSpace R]
    [BorelSpace R] [SecondCountableTopology R] {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (g : Finset Site → R) (K : ℝ)
    (hg : ∀ A, ‖g A‖ ≤ A.card * K) :
    Integrable (fun ω => finLift g (cluster ω 0)) (percolationMeasure L b) := by
  apply ((Auxiliary49.integrable_root_card hb).mul_const K).mono'
    ((Auxiliary52.meas_finLift g).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  by_cases hf : (cluster ω 0).Finite
  · simpa only [Function.comp_apply, finLift, dite_eq_left hf, hf.encard_eq_coe_toFinset_card,
      ENat.toENNReal_coe, ENNReal.toReal_natCast] using hg hf.toFinset
  · simp [Function.comp_apply, finLift, hf, Set.encard_eq_top_iff.mpr hf]

private noncomputable abbrev mark (θ : UnitAddTorus (Fin 6)) (A : Finset Site) : ℂ :=
  ∑ x ∈ A, mFourier x θ

private theorem mark_le_card (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖mark θ A‖ ≤ A.card := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ => Auxiliary23.norm_mFourier_apply_le θ x
    _ = _ := by simp

private theorem root_terms {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let a := fun V : Set Site => (V.encard : ℝ≥0∞).toReal
    let s := fun A => attach L b θ A A
    Integrable (fun ω => finLift (fun A => ‖mark θ A‖ ^ 2) (cluster ω 0) / a (cluster ω 0))
      (percolationMeasure L b) ∧
    Integrable (fun ω => (conj (finLift (mark θ) (cluster ω 0)) * finLift s (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) (percolationMeasure L b) := by
  dsimp only
  let g := fun A : Finset Site => ‖mark θ A‖ ^ 2 / A.card
  let q := fun A : Finset Site => conj (mark θ A) * attach L b θ A A / A.card
  have hg := root_integrable hb g 1 fun A => by
    by_cases hz : (A.card : ℝ) = 0
    · simp [g, hz]
    · have hp : 0 < (A.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      dsimp only [g]
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hp.le), mul_one, div_le_iff₀ hp, sq]
      exact mul_self_le_mul_self (norm_nonneg _) (mark_le_card θ A)
  have hq := root_integrable hb q (susceptibility L b).toReal fun A => by
    dsimp only [q]
    rw [norm_div, norm_mul, RCLike.norm_conj, Complex.norm_natCast]
    by_cases hz : (A.card : ℝ) = 0
    · simp [hz]
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz)), mul_comm _ (A.card : ℝ)]
      exact mul_le_mul (mark_le_card θ A) (attach_bound hL hb θ A A) (norm_nonneg _) (by positivity)
  constructor
  · apply hg.congr (Eventually.of_forall fun ω => ?_)
    by_cases hf : (cluster ω 0).Finite
    · simp [finLift, hf, g, hf.encard_eq_coe_toFinset_card]
    · simp [finLift, hf]
  · apply hq.congr (Eventually.of_forall fun ω => ?_)
    by_cases hf : (cluster ω 0).Finite
    · simp [finLift, hf, q, hf.encard_eq_coe_toFinset_card]
    · simp [finLift, hf]

private def attachCandidates (L : ℕ) (A : Finset (Fin 6 → ℤ)) : Finset (Fin 6 → ℤ) :=
  A.biUnion fun a =>
    (Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))).image
      (fun d => a + d)

private theorem attachWeight_zero_of_notMem (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (hx : x ∉ attachCandidates L A) :
    attachWeight L A x = 0 := by
  unfold attachWeight
  apply Finset.sum_eq_zero
  intro a ha
  have hbox : x - a ∉
      Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
    intro hmem
    apply hx
    unfold attachCandidates
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hmem, ?_⟩⟩
    simp
  exact Bridge.interaction_eq_zero_of_notMem L (x - a) hbox

private noncomputable def attachCandidatesOff (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Finset {x : Fin 6 → ℤ // x ∉ A} :=
  open Classical in (attachCandidates L A).subtype (fun x => x ∉ A)

private theorem attachWeight_zero_of_notMem_off (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : {x : Fin 6 → ℤ // x ∉ A}) (hx : x ∉ attachCandidatesOff L A) :
    attachWeight L A x = 0 := by
  apply attachWeight_zero_of_notMem
  intro hmem
  apply hx
  change x ∈ (attachCandidates L A).subtype (fun x => x ∉ A)
  exact Finset.mem_subtype.mpr hmem

private theorem operator_sum (L : ℕ) (A : Finset Site) (f : Finset Site → ℂ) (ω : Bond → Bool) :
    Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C) ∧
    (∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C) =
      ∑ x ∈ attachCandidatesOff L A,
        (attachWeight L A x : ℂ) * finLift f (cluster (closeAt A ω) x) := by
  classical
  let block (x : {x : Site // x ∉ A}) : clustersOff A ω :=
    ⟨cluster (closeAt A ω) x, x, x.2, rfl⟩
  let E : (Σ B : clustersOff A ω, B.1) ≃ {x : Site // x ∉ A} :=
    { toFun := fun p => ⟨p.2, by
        obtain ⟨y, hy, he⟩ := p.1.2
        apply Auxiliary49.not_mem_of_mem_cluster_closeAt hy
        rw [← he]
        exact p.2.2⟩
      invFun := fun x => ⟨block x, x, mem_cluster_self _ _⟩
      left_inv := by
        rintro ⟨⟨C, hC⟩, x, hx⟩
        have he : cluster (closeAt A ω) x = C := by
          obtain ⟨y, hy, rfl⟩ := hC
          exact cluster_eq_of_mem hx
        cases he
        rfl
      right_inv := fun _ => rfl }
  let g := fun x : {x : Site // x ∉ A} =>
    (attachWeight L A x : ℂ) * finLift f (cluster (closeAt A ω) x)
  have hz (x) (hx : x ∉ attachCandidatesOff L A) : g x = 0 := by
    simp [g, attachWeight_zero_of_notMem_off L A x hx]
  have hs : Summable g := summable_of_ne_finset_zero hz
  let G := fun p : Σ B : clustersOff A ω, B.1 =>
    (attachWeight L A p.2 : ℂ) * finLift f p.1
  have hG : G = g ∘ E := by
    funext p
    rcases p with ⟨⟨C, y, hy, rfl⟩, x, hx⟩
    change _ = (attachWeight L A x : ℂ) * finLift f (cluster (closeAt A ω) x)
    rw [cluster_eq_of_mem hx]
  have hS : Summable G := hG ▸ E.summable_iff.mpr hs
  have hfactor (C : clustersOff A ω) :
      (∑' y : C.1, G ⟨C, y⟩) = ((mergeRate L A C).toReal : ℂ) * finLift f C := by
    simp only [G, tsum_mul_right, ← Complex.ofReal_tsum, Auxiliary49.mergeRate_finite_left]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
  have heq : (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C) =
      fun C => ∑' y : C.1, G ⟨C, y⟩ := funext fun C => (hfactor C).symm
  rw [heq]
  refine ⟨hS.sigma, ?_⟩
  calc
    _ = ∑' p, G p := hS.tsum_sigma.symm
    _ = ∑' x, g x := hG ▸ E.tsum_eq g
    _ = _ := tsum_eq_sum hz

private theorem vertex_integrable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (f : Finset Site → ℂ) (K : ℝ) (hf : ∀ C, ‖f C‖ ≤ C.card * K)
    (x : {x : Site // x ∉ A}) :
    Integrable (fun ω => finLift f (cluster (closeAt A ω) x)) (percolationMeasure L b) := by
  let k := fun ω => cluster (closeAt A ω) (x : Site)
  have hm := (Bridge.measurable_cluster (x : Site)).comp (measurable_closeAt A)
  have hmeas := Bridge.measurable_coe_encard.comp hm
  have hfinite : (∫⁻ ω, ((k ω).encard : ℝ≥0∞) ∂percolationMeasure L b) ≠ ⊤ := by
    have h := (Auxiliary49.offMoment_one_le_susceptibility L b A x x.property).trans_lt (susceptibility_lt_top hb)
    simpa only [offMoment, pow_one, clusterOff_of_notMem x.property, k] using h.ne
  have hi := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfinite
  apply (hi.mul_const K).mono' ((Auxiliary52.meas_finLift f).comp hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  change ‖finLift f (k ω)‖ ≤ ((k ω).encard : ℝ≥0∞).toReal * K
  by_cases h : (k ω).Finite
  · simpa only [finLift, dite_eq_left h, h.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ENNReal.toReal_natCast] using hf h.toFinset
  · simp [finLift, h, Set.encard_eq_top_iff.mpr h]
private theorem operator_integrable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (f : Finset Site → ℂ) (K : ℝ) (hf : ∀ C, ‖f C‖ ≤ C.card * K) :
    Integrable (fun ω => ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C)
      (percolationMeasure L b) := by
  simp_rw [(operator_sum L A f _).2]
  apply integrable_finsetSum
  intro x _
  exact (vertex_integrable hb A f K hf x).const_mul _

private theorem off_mean {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x : Site) (g : Site → ℝ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    Domain.domainMean L b g (U : Set Site)ᶜ x = ∑' z, (twoPointOff L b U x z).toReal * g z := by
  classical
  let μ := percolationMeasure L b
  let E := fun z => {ω : Bond → Bool | z ∈ clusterOff U ω x}
  let k := fun z => (E z).indicator (fun _ => g z)
  have hm (z) : MeasurableSet (E z) := (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem z)
  have hi (z) : Integrable (k z) μ := (integrable_const _).indicator (hm z)
  have hrow := ENNReal.summable_toReal ((row_le L b U x).trans_lt (susceptibility_lt_top hb)).ne
  have hsum : Summable (fun z => ∫ ω, ‖k z ω‖ ∂μ) := by
    apply hrow.of_norm_bounded
    intro z
    have he : (fun ω => ‖k z ω‖) = (E z).indicator (fun _ => ‖g z‖) := by
      funext ω
      by_cases h : ω ∈ E z <;> simp [k,h]
    rw [he, integral_indicator (hm z), setIntegral_const, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (norm_nonneg _))]
    exact mul_le_of_le_one_right measureReal_nonneg (hg z)
  have hfin : ∀ᵐ ω ∂μ, (clusterOff U ω x).Finite := by
    have h := (row_le L b U x).trans_lt (susceptibility_lt_top hb)
    rw [← Auxiliary47.offMoment_one_eq_tsum_twoPointOff, offMoment] at h
    simp only [pow_one] at h
    have hm' := Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)
    exact (ae_lt_top' hm'.aemeasurable h.ne).mono fun ω hw =>
      Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hw)
  unfold Domain.domainMean
  simp_rw [Domain.domain_compl]
  calc
    _ = ∫ ω, ∑' z, k z ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfin] with ω hω
      rw [Domain.liftMark, finLift, dite_eq_left hω, tsum_eq_sum (s := hω.toFinset)]
      · apply Finset.sum_congr rfl
        intro z hz
        exact (Set.indicator_of_mem (show ω ∈ E z from hω.mem_toFinset.mp hz) (fun _ => g z)).symm
      · intro z hz
        exact Set.indicator_of_notMem (show ω ∉ E z from fun h => hz (hω.mem_toFinset.mpr h)) _
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hsum]
      apply tsum_congr
      intro z
      dsimp only [k]
      rw [integral_indicator (hm z), setIntegral_const, smul_eq_mul]
      rfl

private theorem projected_row {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (U : Finset Site) (x : Site) (p : ℂ →L[ℝ] ℝ)
    (hp : ∀ z : Site, ‖p (mFourier z θ)‖ ≤ 1) :
    Domain.domainMean L b (fun z => p (mFourier z θ)) (U : Set Site)ᶜ x = p (row L b θ U x) := by
  rw [off_mean hb _ _ _ hp, row, p.map_tsum (marked_row hb θ U x).1]
  exact tsum_congr fun z => (p.map_smul ((twoPointOff L b U x z).toReal) _).symm

private theorem projected_flux {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A C : Finset Site) (p : ℂ →L[ℝ] ℝ)
    (hp : ∀ z : Site, ‖p (mFourier z θ)‖ ≤ 1) :
    Domain.flux L b (fun z => p (mFourier z θ)) (A : Set Site)ᶜ C =
      p (attach L b θ C (C ∪ A)) := by
  let U := C ∪ A
  have he : (A : Set Site)ᶜ \ (C : Set Site) = (U : Set Site)ᶜ := by
    ext z
    simp [U, and_comm]
  have hs (a : Site) : Summable (fun y : Site => interaction L (y-a) * p (row L b θ U y)) := by
    have hw : Summable (fun y : Site => interaction L (y - a)) :=
      (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
    apply (hw.mul_right (‖p‖ * (susceptibility L b).toReal)).of_norm_bounded
    intro y
    rw [norm_mul, Real.norm_of_nonneg (Bridge.interaction_nonneg ..)]
    apply mul_le_mul_of_nonneg_left _ (Bridge.interaction_nonneg ..)
    exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (marked_row hb θ U y).2 (norm_nonneg _))
  rw [Domain.flux, he, attach, p.map_tsum (attachment_summable hb θ C U).2]
  simp_rw [projected_row hb θ U _ p hp]
  rw [← Summable.tsum_finsetSum (fun a (_ : a ∈ C) => hs a)]
  apply tsum_congr
  intro y
  rw [← Finset.sum_mul]
  exact (p.map_smul (attachWeight L C y) _).symm

private theorem projected_row_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site)
    (x : {x : Site // x ∉ A}) (p : ℂ →L[ℝ] ℝ) (hp : ∀ z : Site, ‖p (mFourier z θ)‖ ≤ 1) :
    HasDerivWithinAt (fun c : ℝ => p (row L c.toNNReal θ A x))
      (p (∫ ω, finLift (fun C => attach L b θ C (C ∪ A)) (cluster (closeAt A ω) x)
        ∂percolationMeasure L b)) (Ici 0) b := by
  have hd := Domain.domain_deriv hL hb (A : Set Site)ᶜ hp x
  have hi := vertex_integrable hb A _ _ (fun C => attach_bound hL hb θ C (C ∪ A)) x
  have he : Domain.growth L b (fun z => p (mFourier z θ)) (A : Set Site)ᶜ x =
      p (∫ ω, finLift (fun C => attach L b θ C (C ∪ A)) (cluster (closeAt A ω) x)
        ∂percolationMeasure L b) := by
    rw [← p.integral_comp_comm hi, Domain.growth]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    dsimp only
    rw [Domain.domain_compl, clusterOff_of_notMem x.property]
    by_cases h : (cluster (closeAt A ω) x).Finite
    · simpa only [finLift, dite_eq_left h] using projected_flux hb θ A h.toFinset p hp
    · simp [finLift, h]
  rw [he] at hd
  have hnear : ∀ᶠ c : ℝ in 𝓝 (b : ℝ), (c.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have hc : Continuous (fun c : ℝ => (c.toNNReal : ℝ≥0∞)) := by fun_prop
    exact (hc.tendsto _).eventually (gt_mem_nhds (by simpa using hb))
  exact hd.congr_of_eventuallyEq ((hnear.filter_mono nhdsWithin_le_nhds).mono fun c hc =>
    (projected_row hc θ A x p hp).symm) (by simpa using (projected_row hb θ A x p hp).symm)

private theorem complex_row_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site)
    (x : {x : Site // x ∉ A}) :
    HasDerivWithinAt (fun c : ℝ => row L c.toNNReal θ A x)
      (∫ ω, finLift (fun C => attach L b θ C (C ∪ A)) (cluster (closeAt A ω) x)
        ∂percolationMeasure L b) (Ici 0) b := by
  have hr := projected_row_deriv hL hb θ A x Complex.reCLM fun z =>
    (Complex.abs_re_le_norm _).trans (Auxiliary23.norm_mFourier_apply_le θ z)
  have hi := projected_row_deriv hL hb θ A x Complex.imCLM fun z =>
    (Complex.abs_im_le_norm _).trans (Auxiliary23.norm_mFourier_apply_le θ z)
  simpa only [Pi.add_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] using
    hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)

private noncomputable abbrev operator (L : ℕ) (A : Finset Site) (f : Finset Site → ℂ) (ω : Bond → Bool) :=
  ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C

private theorem diag_sum (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    attach L b θ A A = ∑ x ∈ attachCandidatesOff L A, (attachWeight L A x : ℂ) * row L b θ A x := by
  classical
  let f := fun x : Site => (attachWeight L A x : ℂ) * row L b θ A x
  have hz (x : Site) (hx : x ∈ A) : f x = 0 := by
    simp [f, row, twoPointOff, clusterOff_of_mem hx]
  calc
    _ = ∑' x, ((A : Set Site)ᶜ).indicator f x := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ A
      · exact (hz x hx).trans (Set.indicator_of_notMem (by simpa using hx : x ∉ (A : Set Site)ᶜ) f).symm
      · exact (Set.indicator_of_mem (show x ∈ (A : Set Site)ᶜ from hx) f).symm
    _ = ∑' x : {x : Site // x ∉ A}, f x := (tsum_subtype ((A : Set Site)ᶜ) f).symm
    _ = _ := tsum_eq_sum fun x hx => by simp [f, attachWeight_zero_of_notMem_off L A x hx]

private theorem attach_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    HasDerivWithinAt (fun c : ℝ => attach L c.toNNReal θ A A)
      (∫ ω, operator L A (fun C => attach L b θ C (C ∪ A)) ω ∂percolationMeasure L b) (Ici 0) b := by
  simp_rw [diag_sum L _ θ A]
  apply (HasDerivWithinAt.fun_sum (u := attachCandidatesOff L A) fun x _ =>
    (complex_row_deriv hL hb θ A x).const_mul (attachWeight L A x : ℂ)).congr_deriv
  simp only [operator, (operator_sum L A (fun C => attach L b θ C (C ∪ A)) _).2]
  rw [integral_finsetSum _ fun x _ =>
    (vertex_integrable hb A _ _ (fun C => attach_bound hL hb θ C (C ∪ A)) x).const_mul _]
  simp_rw [integral_const_mul]

private theorem final_operator {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    let s := fun c C => attach L c θ C C
    let loss := fun C => s b C - attach L b θ C (C ∪ A)
    (∀ᵐ ω ∂percolationMeasure L b, ∀ f ∈ ({s b, loss} : Set (Finset Site → ℂ)),
      Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C)) ∧
    Integrable (operator L A (s b)) (percolationMeasure L b) ∧
    Integrable (operator L A loss) (percolationMeasure L b) ∧
    HasDerivWithinAt (fun c : ℝ => s c.toNNReal A)
      ((∫ ω, operator L A (s b) ω ∂percolationMeasure L b) -
        ∫ ω, operator L A loss ω ∂percolationMeasure L b) (Ici 0) b := by
  intro s loss
  have hs := operator_integrable hb A (s b) _ (fun C => attach_bound hL hb θ C C)
  let M := (susceptibility L b).toReal
  have hl := operator_integrable hb A loss (M + M) fun C => by
    rw [mul_add]
    exact (norm_sub_le ..).trans (add_le_add (attach_bound hL hb θ C C) (attach_bound hL hb θ C (C ∪ A)))
  refine ⟨Eventually.of_forall fun ω f _ => (operator_sum L A f ω).1, hs, hl, ?_⟩
  apply (attach_deriv hL hb θ A).congr_deriv
  rw [← integral_sub hs hl]
  apply integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change _ = (∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift (s b) C) -
    ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift loss C
  rw [← (operator_sum L A (s b) ω).1.tsum_sub (operator_sum L A loss ω).1]
  apply tsum_congr
  intro C
  rw [← mul_sub]
  by_cases h : C.1.Finite
  · simp [finLift, h, loss]
  · simp [finLift, h]

end Auxiliary78

set_option linter.unusedVariables false in
/-- The exterior derivative uses the fixed-set Fourier mark. -/
theorem fourier_attachment_fixed_set_derivative_of_inputs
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let T := fun A (f : Finset Site → ℂ) ω =>
      ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C
    let α := (clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) : ℂ)⁻¹ *
      rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift (s β) A)
    let n := fun A => s β A - α * F A
    let μ := percolationMeasure L β
    let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
    Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ A U,
      (∀ x : Site, Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
      Summable (fun x : Site => (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
    (∀ A C, Disjoint A C →
      n (A ∪ C) = n A + n C - ℓ A C - ℓ C A ∧
      ‖ℓ A C‖ ≤ (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)).toReal) ∧
    ∀ A,
      (∀ᵐ ω ∂percolationMeasure L β,
        ∀ f ∈ ({s β, fun C => ℓ C A} : Set (Finset Site → ℂ)),
          Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C)) ∧
      Integrable (T A (s β)) (percolationMeasure L β) ∧
      Integrable (T A (fun C => ℓ C A)) (percolationMeasure L β) ∧
      HasDerivWithinAt (fun b : ℝ => s b.toNNReal A)
        ((∫ ω, T A (s β) ω ∂percolationMeasure L β) -
          ∫ ω, T A (fun C => ℓ C A) ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ) := by
  classical
  -- The finite-volume spatial merger formula and revealed-cluster law in PercLib
  -- supply the first two inputs directly for the domain approximation.
  clear h_merger_generator_deriv h_cluster_conditioning_indep
  intro Site F attach s ℓ T α n μ a
  obtain ⟨h₁,h₂⟩ := Auxiliary78.root_terms hL hβ θ
  refine ⟨h₁, h₂, fun b hb A U => Auxiliary78.attachment_summable hb θ A U, ?_, fun A =>
    Auxiliary78.final_operator hL hβ θ A⟩
  intro A C hAC
  obtain ⟨_, _, hs, he, _⟩ := h_exterior_deletion_loss_nonneg L hL β hβ A C hAC 1 le_rfl
  refine ⟨Auxiliary78.merger hβ θ hAC α, ?_⟩
  rw [he]
  exact Auxiliary78.attach_loss hβ θ A C hs

end Z6
