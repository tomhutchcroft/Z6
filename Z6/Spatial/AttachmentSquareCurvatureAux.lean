module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Bridge.Critical

/-! # Attachment-square weights -/

public section

open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary105

abbrev Site := Fin 6 → ℤ
abbrev Sample := Finset Site × (Site × Site)

private def mapBond (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) : Bond ≃ Bond where
  toFun b := ⟨b.1.map e, (Sym2.isDiag_map e.injective).not.mpr b.2⟩
  invFun b := ⟨b.1.map e.symm, (Sym2.isDiag_map e.symm.injective).not.mpr b.2⟩
  left_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp
  right_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp

private noncomputable def mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) :
    (Bond → Bool) ≃ᵐ (Bond → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (mapBond e)

private theorem mapConfig_apply (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) (h : x ≠ y) :
    mapConfig e ω ⟨s(e x, e y), Sym2.mk_isDiag_iff.not.mpr (e.injective.ne h)⟩ =
      ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) (mapBond e) ω
    ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩

private theorem mem_cluster_mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) : e y ∈ cluster (mapConfig e ω) (e x) ↔ y ∈ cluster ω x := by
  have hadj (u v : Fin 6 → ℤ) :
      (∃ h : e u ≠ e v, mapConfig e ω ⟨s(e u, e v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
    constructor
    · rintro ⟨h, hω⟩
      have h' := fun huv => h (congrArg e huv)
      exact ⟨h', (mapConfig_apply e ω u v h').symm.trans hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨e.injective.ne h, (mapConfig_apply e ω u v h).trans hω⟩
  simp only [cluster, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift
      (p := fun a b => ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
      e.symm (fun u v huv => by
      apply (hadj (e.symm u) (e.symm v)).1
      simpa only [Equiv.apply_symm_apply] using huv) _ _ h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'
  · exact Relation.ReflTransGen.lift e (fun u v => (hadj u v).2) _ _

private theorem mapConfig_preserving (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x)) :
    MeasurePreserving (mapConfig e) (percolationMeasure L β) (percolationMeasure L β) := by
  refine ⟨(mapConfig e).measurable, ?_⟩
  unfold percolationMeasure
  apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ (mapBond e))
  congr 1
  exact congrArg Measure.infinitePi (funext fun ⟨b, hb⟩ => by
    induction b using Sym2.ind with
    | _ u v => simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.lift_mk, hJ])

private def swapCoords (i j : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

private theorem swap_interaction (L : ℕ) (i j : Fin 6) (x y : Site) :
    interaction L (swapCoords i j y - swapCoords i j x) = interaction L (y - x) := by
  let e := swapCoords i j
  change interaction L (e (y - x)) = interaction L (y - x)
  have hz : e (y - x) = 0 ↔ y - x = 0 := e.injective.eq_iff (b := 0)
  have hb : (∀ k, |e (y - x) k| ≤ (L : ℤ)) ↔ ∀ k, |(y - x) k| ≤ (L : ℤ) :=
    ((Equiv.swap i j).surjective.forall (p := fun k => |(y - x) k| ≤ (L : ℤ))).symm
  simp only [interaction, ne_eq, hz, hb]

private theorem mem_relabel (e : Site ≃ Site) (A : Finset Site) (x : Site) :
    e x ∈ e.finsetCongr A ↔ x ∈ A := by
  rw [Equiv.finsetCongr_apply]
  exact Finset.mem_map' e.toEmbedding

private theorem closeAt_relabel (e : Site ≃ Site) (A : Finset Site) (ω : Bond → Bool) :
    closeAt (e.finsetCongr A) (mapConfig e ω) = mapConfig e (closeAt A ω) := by
  classical
  funext b
  obtain ⟨b, rfl⟩ := (mapBond e).surjective b
  obtain ⟨b, hb⟩ := b
  induction b using Sym2.ind with
  | _ x y =>
    have hxy := Sym2.mk_isDiag_iff.not.mp hb
    simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, closeAt, Sym2.mem_iff,
      and_or_left, exists_or, exists_eq_right, mem_relabel, mapConfig_apply e ω x y hxy]
    rw [mapConfig_apply e (closeAt A ω) x y hxy]
    simp only [closeAt, Sym2.mem_iff, and_or_left, exists_or, exists_eq_right]

private theorem twoPointOff_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (A : Finset Site) (x y : Site) :
    twoPointOff L β (e.finsetCongr A) (e x) (e y) = twoPointOff L β A x y := by
  unfold twoPointOff
  have hm : MeasurableSet {ω | e y ∈ clusterOff (e.finsetCongr A) ω (e x)} :=
    Auxiliary47.measurable_clusterOff' _ _ (measurableSet_mem (e y))
  rw [← (mapConfig_preserving L β e hJ).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, clusterOff, mem_relabel, closeAt_relabel,
    mem_cluster_mapConfig]

private theorem attachMeasure_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (A : Finset Site) (z : Site) :
    attachMeasure L β (e.finsetCongr A) (e z) = attachMeasure L β A z := by
  classical
  let E := e.subtypeEquiv (p := fun x => x ∉ A) (q := fun x => x ∉ e.finsetCongr A)
    (fun x => (not_congr (mem_relabel e A x)).symm)
  unfold attachMeasure
  rw [← E.tsum_eq]
  refine tsum_congr fun x => ?_
  change ENNReal.ofReal (attachWeight L (e.finsetCongr A) (e x)) *
    twoPointOff L β (e.finsetCongr A) (e x) (e z) = _
  rw [twoPointOff_relabel L β e hJ]
  simp only [attachWeight, Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply, hJ]

private theorem root_atom_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site) (h0 : e 0 = 0)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x)) (A : Finset Site) :
    percolationMeasure L β {ω | cluster ω 0 = (e.finsetCongr A : Set Site)} =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} := by
  rw [← (mapConfig_preserving L β e hJ).measure_preimage
    (measurableSet_cluster_eq 0 _).nullMeasurableSet]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · intro hw
    ext z
    have hz := mem_cluster_mapConfig e ω 0 z
    rw [h0, hw] at hz
    exact hz.symm.trans (mem_relabel e A z)
  · intro hw
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz := mem_cluster_mapConfig e ω 0 z
    rw [h0, hw] at hz
    exact hz.trans (mem_relabel e A z).symm

private theorem cE_eq_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) (z : Site) :
    (∫⁻ ω, mergeRate L A (clusterOff A ω z) ∂percolationMeasure L b) =
      attachMeasure L b A z := by
  classical
  unfold attachMeasure
  have hmeas (x : Site) : MeasurableSet {ω : Bond → Bool | z ∈ clusterOff A ω x} := by
    exact Auxiliary47.measurable_clusterOff' A x (measurableSet_mem z)
  have he (ω : Bond → Bool) : mergeRate L A (clusterOff A ω z) =
      ∑' x : {x : Site // x ∉ A},
        {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
          (fun _ => ENNReal.ofReal (attachWeight L A x)) ω := by
    rw [Auxiliary49.mergeRate_finite_left,
      tsum_subtype (clusterOff A ω z) (fun x => ENNReal.ofReal (attachWeight L A x))]
    change _ = ∑' x : ↥((A : Set Site)ᶜ), _
    rw [tsum_subtype (A : Set Site)ᶜ (fun x =>
      {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
        (fun _ => ENNReal.ofReal (attachWeight L A x)) ω)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hn : x ∉ clusterOff A ω z := by
        by_cases hz : z ∈ A
        · simp [clusterOff_of_mem hz]
        · rw [clusterOff_of_notMem hz]
          exact fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt hz h hx
      simp [Set.indicator_apply, hx, hn]
    · have hs : x ∈ clusterOff A ω z ↔ z ∈ clusterOff A ω x := by
        by_cases hz : z ∈ A
        · rw [clusterOff_of_mem hz, clusterOff_of_notMem hx]
          have h := Auxiliary49.not_mem_of_mem_cluster_closeAt (A := A) (ω := ω) (y := z) hx
          exact ⟨False.elim, fun hz' => (h hz' hz).elim⟩
        · rw [clusterOff_of_notMem hx, clusterOff_of_notMem hz]
          exact mem_cluster_comm _ _ _
      simp [Set.indicator_apply, hx, hs]
  simp_rw [he]
  rw [lintegral_tsum fun (x : {x : Site // x ∉ A}) =>
    (measurable_const.indicator (hmeas x)).aemeasurable]
  exact tsum_congr fun x => by rw [lintegral_indicator_const (hmeas x)]; rfl

theorem tsum_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) :
    (∑' z, attachMeasure L b A z) = attachMoment L b A 1 := by
  unfold attachMeasure attachMoment
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]

theorem attachMeasure_ne_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    attachMeasure L b A z ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (le_tsum _ z)

private theorem contact_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L b (fourierMark θ) A =
      ((flowG L b * chiReal L b * A.card : ℝ) : ℂ)⁻¹ *
        ∑' z, (attachMeasure L b A z).toReal • mFourier z θ := by
  let M (z : Site) (ω : Bond → Bool) := mergeRate L A (clusterOff A ω z)
  have hM (z : Site) : Measurable (M z) := Auxiliary214.measurable_ext L A z
  have hfin (z : Site) (ω : Bond → Bool) : M z ω ≠ ⊤ :=
    (Auxiliary57.mergeRate_lt_top L A _).ne
  have hnorm (z : Site) :
      (∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ ∂percolationMeasure L b) ≤
        attachMeasure L b A z := by
    rw [← cE_eq_attachMeasure]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul, ← ofReal_norm (x := ((M z ω).toReal : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin z ω)]
    exact mul_le_of_le_one_right' (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ z))
  have hint (z : Site) :
      (∫ ω, ((M z ω).toReal : ℂ) * mFourier z θ ∂percolationMeasure L b) =
        ((attachMeasure L b A z).toReal : ℂ) * mFourier z θ := by
    rw [integral_mul_const, integral_complex_ofReal,
      integral_toReal (hM z).aemeasurable (ae_of_all _ fun ω => (hfin z ω).lt_top),
      cE_eq_attachMeasure]
  have hs : (∑' z, ∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ
      ∂percolationMeasure L b) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (tsum_le_tsum hnorm)
  rw [Auxiliary214.contactOperator_fourierMark_coe hL hb θ A]
  change _ * (∫ ω, ∑' z, ((M z ω).toReal : ℂ) * mFourier z θ
    ∂percolationMeasure L b) = _
  have hmeas (z : Site) : AEStronglyMeasurable
      (fun ω => ((M z ω).toReal : ℂ) * mFourier z θ) (percolationMeasure L b) :=
    ((Complex.measurable_ofReal.comp (hM z).ennreal_toReal).mul_const _).aestronglyMeasurable
  rw [integral_tsum hmeas hs]
  simp only [hint, Complex.real_smul]

private theorem attachMeasure_le {L : ℕ} {b : ℝ≥0} (A : Finset Site) (z : Site) :
    open Classical in
    attachMeasure L b A z ≤
      ∑' a : Site, (if a ∈ A then ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) *
        twoPoint L b (z-y) else 0) := by
  classical
  have ht (x : Site) : twoPointOff L b A x z ≤ twoPoint L b (z-x) := by
    rw [← Auxiliary214.measure_mem_cluster]
    exact measure_mono fun ω h => Auxiliary214.clusterOff_subset A ω x h
  calc
    _ ≤ ∑' x : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_le_tsum fun x => mul_le_mul_right (ht x) _
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_comp_le_tsum_of_injective
        (f := (Subtype.val : ↥((A : Set Site)ᶜ) → Site)) Subtype.val_injective
        (fun x => ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x))
    _ = _ := by
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      let f (a : Site) := ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      change (∑ a ∈ A, f a) = _
      rw [← Finset.tsum_subtype A f]
      change (∑' a : (A : Set Site), f a) = _
      rw [tsum_subtype (A : Set Site) f]
      exact tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha, f]

private theorem rootProb_mem_sum {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    open Classical in
    (∑' A : Finset Site, if a ∈ A then percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} else 0) = twoPoint L b a := by
  classical
  rw [twoPoint_eq_lintegral, lintegral_comp_cluster_eq_tsum hb]
  exact tsum_congr fun A => by by_cases ha : a ∈ A <;> simp [ha]

private theorem joining_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∑' A : Finset Site, percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} * attachMeasure L b A z) ≤
      ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
        twoPoint L b (z - a - d) := by
  classical
  refine (tsum_le_tsum fun A => mul_le_mul_right (attachMeasure_le A z) _).trans_eq ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  let f (y : Site) := ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
  have he (A : Finset Site) : percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} * (if a ∈ A then ∑' y, f y else 0) =
      (if a ∈ A then percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} else 0) * ∑' y, f y := by split_ifs <;> simp
  simp_rw [show (fun y : Site => ENNReal.ofReal (interaction L (y - a)) * twoPoint L b (z - y)) = f from rfl,
    he, ENNReal.tsum_mul_right, rootProb_mem_sum hb]
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addLeft a).tsum_eq
    (fun y => twoPoint L b a * f y)]
  refine tsum_congr fun d => ?_
  simp only [Equiv.coe_addLeft, f, add_sub_cancel_left, mul_assoc]
  congr 2
  abel

theorem coord_sq_le (x : Site) (i : Fin 6) :
    (x i : ℝ) ^ 2 ≤ ‖latticeEuclid x‖ ^ 2 := by
  have h : |(x i : ℝ)| ≤ ‖latticeEuclid x‖ :=
    PiLp.norm_apply_le (latticeEuclid x) i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem radial_sq (x : Site) :
    ‖latticeEuclid x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [latticeEuclid, Real.norm_eq_abs]

private theorem lattice_add (x y : Site) :
    latticeEuclid (x + y) = latticeEuclid x + latticeEuclid y := by
  ext i
  simp [latticeEuclid]

theorem lattice_sub (x y : Site) :
    latticeEuclid (x - y) = latticeEuclid x - latticeEuclid y := by
  ext i
  simp [latticeEuclid]

theorem sub_norm_sq_le (x y : EuclideanSpace ℝ (Fin 6)) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := mul_nonneg (sub_nonneg.mpr (norm_sub_le x y))
    (show 0 ≤ ‖x‖ + ‖y‖ + ‖x - y‖ by positivity)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private noncomputable def quadraticWeight (x : Site) : ℝ≥0∞ :=
  1 + Auxiliary103.radial 2 x

private theorem quadraticWeight_add (x y : Site) :
    quadraticWeight (x + y) ≤ 2 * (quadraticWeight x * quadraticWeight y) := by
  have h := sub_norm_sq_le (latticeEuclid x) (-latticeEuclid y)
  rw [sub_neg_eq_add, norm_neg] at h
  rw [quadraticWeight, quadraticWeight, quadraticWeight, Auxiliary103.radial, Auxiliary103.radial,
    Auxiliary103.radial, lattice_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
    ← ENNReal.ofReal_add zero_le_one (sq_nonneg _), ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
  simp only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ‖latticeEuclid x‖ ^ 2),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg (sq_nonneg ‖latticeEuclid x‖) (sq_nonneg ‖latticeEuclid y‖)]

private theorem quadraticWeight_sub (x y : Site) :
    quadraticWeight (x - y) ≤ 2 * (quadraticWeight x + quadraticWeight y) := by
  have h := sub_norm_sq_le (latticeEuclid x) (latticeEuclid y)
  simp only [quadraticWeight, Auxiliary103.radial, lattice_sub]
  calc
    _ ≤ 1 + ENNReal.ofReal (2 * (‖latticeEuclid x‖ ^ 2 + ‖latticeEuclid y‖ ^ 2)) :=
      add_le_add_right (ENNReal.ofReal_le_ofReal h) 1
    _ = 1 + 2 * (ENNReal.ofReal (‖latticeEuclid x‖ ^ 2) +
        ENNReal.ofReal (‖latticeEuclid y‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      norm_num
    _ ≤ _ := by
      generalize ENNReal.ofReal (‖latticeEuclid x‖ ^ 2) = a
      generalize ENNReal.ofReal (‖latticeEuclid y‖ ^ 2) = b
      rw [show (1 + a + (1 + b) : ℝ≥0∞) = 2 + (a + b) by ring, mul_add, ← mul_add 2 a b, mul_add 2 2 (a+b)]
      exact add_le_add_left (show (1 : ℝ≥0∞) ≤ 2 * 2 by norm_num) _

private theorem mean_attachment_quadratic_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
      ∑' z, quadraticWeight z * attachMeasure L β A z) < ⊤ := by
  let U := quadraticWeight
  let T := twoPoint L β
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hT₂ : (∑' z, Auxiliary103.radial 2 z * T z) < ⊤ := by
    have hu := Auxiliary103.twoPoint_weighted hL hβ 2
    simp_rw [normalizedTwoPoint, ENNReal.ofReal_div_of_pos hχ,
      ENNReal.ofReal_toReal (twoPoint_ne_top L β _), div_eq_mul_inv, ← mul_assoc,
      ENNReal.tsum_mul_right] at hu
    change (∑' z, Auxiliary103.radial 2 z * twoPoint L β z) < ⊤
    rcases ENNReal.mul_lt_top_iff.mp hu with h | h | h
    · exact h.1
    · simpa only [h] using ENNReal.zero_lt_top
    · simp at h
  have hT : (∑' z, U z * T z) < ⊤ := by
    simp only [U, quadraticWeight, add_mul, one_mul, tsum_add, T, tsum_twoPoint]
    exact ENNReal.add_lt_top.2 ⟨susceptibility_lt_top hβ, hT₂⟩
  have hJ : (∑' z, U z * J z) < ⊤ := by
    let S := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [J, Bridge.interaction_eq_zero_of_notMem L z hz])]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top
  have hU (a d v : Site) : U (a+d+v) ≤ 4 * ((U a * U d) * U v) := by
    calc
      _ ≤ 2 * (U (a+d) * U v) := quadraticWeight_add _ _
      _ ≤ 2 * ((2 * (U a * U d)) * U v) :=
        mul_le_mul_right (mul_le_mul_left (quadraticWeight_add a d) _) _
      _ = _ := by ring
  change (∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * ∑' z, U z * attachMeasure L β A z) < ⊤
  have hreorder (A : Finset Site) (z : Site) :
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (U z * attachMeasure L β A z) =
        U z * (percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          attachMeasure L β A z) := by ac_rfl
  simp_rw [← ENNReal.tsum_mul_left, hreorder]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine (tsum_le_tsum fun z => mul_le_mul_right (joining_upper hβ z) (U z)).trans_lt ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun z a => ∑' d : Site, U z * (T a * J d * T (z-a-d)))]
  refine (tsum_le_tsum (g := fun a : Site => ∑' d : Site, ∑' v : Site,
    (4 * (U a * T a)) * ((U d * J d) * (U v * T v))) fun a => ?_).trans_lt ?_
  · rw [tsum_comm]
    refine tsum_le_tsum fun d => ?_
    rw [← (Equiv.addLeft (a+d)).tsum_eq (fun z => U z * (T a * J d * T (z-a-d)))]
    refine tsum_le_tsum fun v => ?_
    simp only [Equiv.coe_addLeft, show ∀ v : Site, a+d+v-a-d = v by intro; abel]
    exact (mul_le_mul_left (hU a d v) (T a * J d * T v)).trans_eq (by ac_rfl)
  · simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (show (4 : ℝ≥0∞) < ⊤ by norm_num) hT) (ENNReal.mul_lt_top hJ hT)

@[expose] noncomputable def bracketAtom (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} / A.card

@[expose] noncomputable def displacementWeight (L : ℕ) (β : ℝ≥0) (p : Sample) : ℝ≥0∞ :=
  bracketAtom L β p.1 * (attachMeasure L β p.1 p.2.1 * attachMeasure L β p.1 p.2.2)

@[expose] def displacement (p : Sample) : Site :=
  p.2.1 - p.2.2

private theorem square_quadratic_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' p, quadraticWeight (displacement p) * displacementWeight L β p) < ⊤ := by
  let U := quadraticWeight
  let s := attachMeasure L β
  let w := bracketAtom L β
  let χ := susceptibility L β
  have hmass (A : Finset Site) :
      w A * (∑' z, s A z) ≤ percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * χ := by
    rw [show w A * (∑' z, s A z) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * ((∑' z, s A z) / A.card) by
      simp only [w, bracketAtom, div_eq_mul_inv]
      ac_rfl]
    apply mul_le_mul_right
    rw [show (∑' z, s A z) = attachMoment L β A 1 from tsum_attachMeasure L β A]
    exact ENNReal.div_le_of_le_mul (by
      simpa only [mul_comm] using Auxiliary49.attachMoment_one_le hL β A)
  rw [tsum_prod']
  calc
    _ ≤ ∑' A : Finset Site, ∑' p : Site × Site,
        2 * (w A * ((U p.1 * s A p.1) * s A p.2) +
          w A * (s A p.1 * (U p.2 * s A p.2))) := by
      refine tsum_le_tsum fun A => tsum_le_tsum fun p => ?_
      exact (mul_le_mul_left (quadraticWeight_sub p.1 p.2) _).trans_eq
        (by simp only [add_mul, mul_add, displacementWeight, w, s]; ac_rfl)
    _ = ∑' A : Finset Site,
        4 * ((w A * ∑' z, s A z) * ∑' z, U z * s A z) := by
      refine tsum_congr fun A => ?_
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      generalize w A = a
      generalize (∑' z, s A z) = b
      generalize (∑' z, U z * s A z) = c
      ring
    _ ≤ ∑' A : Finset Site, (4 * χ) *
        (percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * ∑' z, U z * s A z) := by
      refine tsum_le_tsum fun A => ?_
      exact (mul_le_mul_right (mul_le_mul_left (hmass A) _) _).trans_eq (by ac_rfl)
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num : (4 : ℝ≥0∞) < ⊤) (susceptibility_lt_top hβ))
        (mean_attachment_quadratic_lt_top hL hβ)

theorem square_mass_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' p, displacementWeight L β p) < ⊤ :=
  (tsum_le_tsum (fun p => le_mul_of_one_le_left' (show 1 ≤ quadraticWeight (displacement p) from
    le_add_right le_rfl))).trans_lt (square_quadratic_lt_top hL hβ)

theorem square_radial_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' p, ENNReal.ofReal (‖latticeEuclid (displacement p)‖ ^ 2) *
      displacementWeight L β p) < ⊤ :=
  (tsum_le_tsum (fun p => mul_le_mul_left (show Auxiliary103.radial 2 (displacement p) ≤
    quadraticWeight (displacement p) from le_add_left le_rfl) _)).trans_lt
    (square_quadratic_lt_top hL hβ)

theorem square_axis_moment {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' p, (displacement p 0 : ℝ) ^ 2 * (displacementWeight L β p).toReal) =
      (∑' p, ‖latticeEuclid (displacement p)‖ ^ 2 * (displacementWeight L β p).toReal) / 6 := by
  let q (p : Sample) := (displacementWeight L β p).toReal
  have hs := ENNReal.summable_toReal (square_radial_lt_top hL hβ).ne
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  have hcoord (i : Fin 6) : Summable (fun p => (displacement p i : ℝ) ^ 2 * q p) :=
    hs.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (fun p => mul_le_mul_of_nonneg_right (coord_sq_le (displacement p) i) ENNReal.toReal_nonneg)
  have hdiag (i : Fin 6) :
      (∑' p, (displacement p i : ℝ) ^ 2 * q p) = ∑' p, (displacement p 0 : ℝ) ^ 2 * q p := by
    let e := swapCoords i 0
    let E : Sample ≃ Sample := e.finsetCongr.prodCongr (e.prodCongr e)
    have he (p : Sample) : displacementWeight L β (E p) = displacementWeight L β p := by
      change bracketAtom L β (e.finsetCongr p.1) *
        (attachMeasure L β (e.finsetCongr p.1) (e p.2.1) *
          attachMeasure L β (e.finsetCongr p.1) (e p.2.2)) = _
      rw [attachMeasure_relabel L β e (swap_interaction L i 0),
        attachMeasure_relabel L β e (swap_interaction L i 0)]
      simp only [displacementWeight, bracketAtom]
      rw [root_atom_relabel L β e rfl (swap_interaction L i 0)]
      simp only [Equiv.finsetCongr_apply, Finset.card_map]
    have hd (p : Sample) : displacement (E p) i = displacement p 0 := by
      change e p.2.1 i - e p.2.2 i = p.2.1 0 - p.2.2 0
      simp [e, swapCoords]
    simpa only [q, he, hd] using (E.tsum_eq (fun p =>
      (displacement p i : ℝ) ^ 2 * q p)).symm
  change (∑' p, (displacement p 0 : ℝ) ^ 2 * q p) = _
  simp_rw [radial_sq, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun i _ => hcoord i)]
  simp_rw [hdiag]
  simp

private theorem row_transform {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (A : Finset Site) (θ : UnitAddTorus (Fin 6)) :
    (∑' p : Site × Site, (attachMeasure L β A p.1 * attachMeasure L β A p.2).toReal •
      mFourier (p.1 - p.2) θ) =
      ((((flowG L β * chiReal L β * A.card) ^ 2 *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2 : ℝ)) : ℂ) := by
  let f (z : Site) : ℂ := (attachMeasure L β A z).toReal • mFourier z θ
  have hs : Summable (fun z => (attachMeasure L β A z).toReal) :=
    ENNReal.summable_toReal (by
      rw [tsum_attachMeasure]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A))
  have hf : Summable fun z => ‖f z‖ := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)
  have hfc : Summable fun z => ‖conj (f z)‖ := by simpa using hf
  have hprod : (∑' p : Site × Site,
      (attachMeasure L β A p.1 * attachMeasure L β A p.2).toReal • mFourier (p.1 - p.2) θ) =
      (∑' z, f z) * conj (∑' z, f z) := by
    rw [RCLike.conj_tsum, tsum_mul_tsum_of_summable_norm hf hfc]
    refine tsum_congr fun p => ?_
    simp only [f, Complex.real_smul, map_mul, Complex.conj_ofReal, ENNReal.toReal_mul,
      Complex.ofReal_mul, sub_eq_add_neg, mFourier_add, mFourier_neg]
    ring
  rw [hprod, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  congr 1
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [f, attachMeasure, attachWeight]
  have hden : 0 < flowG L β * chiReal L β * (A.card : ℝ) :=
    mul_pos (mul_pos hG (chiReal_pos (by simpa using hβ))) (by exact_mod_cast hA.card_pos)
  rw [contact_series hL hβ]
  change ‖∑' z, f z‖ ^ 2 =
    (flowG L β * chiReal L β * ↑A.card) ^ 2 *
      ‖((flowG L β * chiReal L β * ↑A.card : ℝ) : ℂ)⁻¹ * ∑' z, f z‖ ^ 2
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden.le]
  generalize flowG L β * chiReal L β * (A.card : ℝ) = d at hden ⊢
  rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hden.ne'), one_mul]

theorem square_transform {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (θ : UnitAddTorus (Fin 6)) :
    (volumeBiased L β fun K =>
      (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal =
      (∑' p, (displacementWeight L β p).toReal • mFourier (displacement p) θ).re /
        (flowG L β ^ 2 * chiReal L β ^ 3) := by
  let f (p : Sample) := (displacementWeight L β p).toReal • mFourier (displacement p) θ
  have hf : Summable f := by
    apply Summable.of_norm
    refine (ENNReal.summable_toReal (square_mass_lt_top hL hβ).ne).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)
  change _ = (∑' p, f p).re / _
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hβ (fun K =>
    (K.encard : ℝ≥0∞) * (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2),
    ENNReal.toReal_div, ← chiReal_coe,
    ENNReal.tsum_toReal_eq (fun A => ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by simp) (by simp))), hf.tsum_prod, Complex.re_tsum hf.prod]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm, ← tsum_div_const]
  refine tsum_congr fun A => ?_
  have he (p : Site × Site) : f (A,p) =
      ((bracketAtom L β A).toReal : ℂ) *
        ((attachMeasure L β A p.1 * attachMeasure L β A p.2).toReal • mFourier (p.1 - p.2) θ) := by
    simp only [f, displacementWeight, displacement, ENNReal.toReal_mul, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  simp_rw [he, tsum_mul_left, row_transform hL hβ hG A]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    bracketAtom, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hχ : chiReal L β ≠ 0 := (chiReal_pos (by simpa using hβ)).ne'
  field_simp

end Z6.Auxiliary105
