module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Evolution.AlternatingClusterKernel
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.AlternatingKernelRayleighError
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.PairNormalizedContactMomentAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Estimates for the mixed contact mass increment

The two earlier path series bound the mixed mass. The equal-time boundary form supplies the mass
to subtract.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary149

open Auxiliary77 (Site Shape shift weight)

private theorem incidence_ne_top (L : ℕ) (t : ℝ≥0) (A B : Shape) :
    Auxiliary93.kernel L t A.1 B.1 ≠ ⊤ := by
  unfold Auxiliary93.kernel
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L A.1) (Auxiliary257.summable_attachWeight L A.1))
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L B.1) (Auxiliary257.summable_attachWeight L B.1))) ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_right' prob_le_one

private theorem incidence_real (L : ℕ) (t : ℝ≥0) (A B : Shape) :
    Auxiliary93.kernel L t A.1 B.1 = ENNReal.ofReal (Auxiliary77.contact L t A B) := by
  apply (ENNReal.toReal_eq_toReal_iff' (incidence_ne_top L t A B) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Auxiliary77.contact_nonneg L t A B)]
  exact Auxiliary93.kernel_real L t A.1 B.1 A.2 B.2

private theorem phase_zero (z : Site) : mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by
  simp [mFourier]

theorem mixed_zero (L : ℕ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A B : Shape) :
    let x := (∑' z : Site, Auxiliary93.kernel L t A.1 (shift B z).1) /
      ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)
    x ≠ ⊤ ∧
      (∑' z : Site, mFourier z (0 : UnitAddTorus (Fin 6)) *
        markedContactKernel L t (fun _ _ _ _ => 1) A.1 (shift B z).1) /
        ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ) = (x.toReal : ℂ) := by
  dsimp only
  have hden : 0 < chiReal L t * (A.1.card : ℝ) * (B.1.card : ℝ) :=
    mul_pos (mul_pos (chiReal_pos (by simpa using ht)) (Nat.cast_pos.mpr A.2.card_pos))
      (Nat.cast_pos.mpr B.2.card_pos)
  have hs : Summable (fun z : Site => Auxiliary77.contact L t A (shift B z)) :=
    (Auxiliary77.majorant_summable ht A B).of_nonneg_of_le
      (fun _ => Auxiliary77.contact_nonneg ..) (Auxiliary77.contact_shift_le L t A B)
  have he : (∑' z : Site, Auxiliary93.kernel L t A.1 (shift B z).1) =
      ENNReal.ofReal (∑' z : Site, Auxiliary77.contact L t A (shift B z)) := by
    simp_rw [incidence_real]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => Auxiliary77.contact_nonneg ..) hs).symm
  refine ⟨ENNReal.div_ne_top (he ▸ ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_ne_zero_iff.mpr hden), ?_⟩
  rw [he, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => Auxiliary77.contact_nonneg ..), Complex.ofReal_div,
    Complex.ofReal_tsum]
  simp_rw [phase_zero, one_mul, Auxiliary257.markedContactKernel_one]
  congr 2
  funext z
  exact congrArg (fun x : ℝ => (x : ℂ))
    (Auxiliary93.kernel_real L t A.1 (shift B z).1 A.2 (shift B z).2)

theorem mixed_mass_finite {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (M : Shape → Shape → ℝ) (hM : ∀ A B,
      M A B = ((∑' z : Site, Auxiliary93.kernel L t A.1 (shift B z).1) /
        ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)).toReal) :
    (∑' A, ∑' B, ENNReal.ofReal (weight L s a A * weight L t a B * M A B)) ≤ 1 := by
  have hw₀ (b : ℝ≥0) (A : Shape) : 0 ≤ weight L b a A := ENNReal.toReal_nonneg
  have hone (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      (∑' A, ENNReal.ofReal (weight L b a A)) = 1 := by
    simpa only [Auxiliary77.weight, ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hb a _)] using
      Auxiliary77.rawWeight_total hb a
  have hMle (A B : Shape) : M A B ≤ 1 := by
    have hsum := (Auxiliary77.majorant_summable ht A B).of_nonneg_of_le
      (fun _ => Auxiliary77.contact_nonneg ..) (Auxiliary77.contact_shift_le L t A B)
    have hden : 0 < chiReal L t * (A.1.card : ℝ) * (B.1.card : ℝ) :=
      mul_pos (mul_pos (chiReal_pos (by simpa using ht)) (Nat.cast_pos.mpr A.2.card_pos))
        (Nat.cast_pos.mpr B.2.card_pos)
    rw [hM, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le, div_le_one hden]
    simp_rw [incidence_real, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => Auxiliary77.contact_nonneg ..) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => Auxiliary77.contact_nonneg ..),
      ← Auxiliary77.majorant_total hL ht A B]
    exact hsum.tsum_le_tsum (Auxiliary77.contact_shift_le L t A B) (Auxiliary77.majorant_summable ht A B)
  calc
    _ ≤ ∑' A, ∑' B, ENNReal.ofReal (weight L s a A) * ENNReal.ofReal (weight L t a B) := by
      refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
      rw [← ENNReal.ofReal_mul (hw₀ s A)]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (mul_nonneg (hw₀ s A) (hw₀ t B)) (hMle A B))
    _ = 1 := by simp_rw [ENNReal.tsum_mul_left, hone t ht, mul_one, hone s hs]

private abbrev Sample := (Bond → Bool) × (Bond → Bool)
private abbrev present (q : Sample) (e : Bond) := q.1 e || q.2 e
private noncomputable abbrev coupling (L : ℕ) (s t : ℝ≥0) :=
  (percolationMeasure L s).prod (percolationMeasure L (t - s))

private theorem measurable_present : Measurable present :=
  measurable_pi_iff.mpr fun e => by
    change Measurable ((fun b : Bool × Bool => b.1 || b.2) ∘ fun q : Sample => (q.1 e, q.2 e))
    exact (measurable_of_finite _).comp
      (((measurable_pi_apply e).comp measurable_fst).prodMk
        ((measurable_pi_apply e).comp measurable_snd))

private theorem map_present (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    (coupling L s t).map present = percolationMeasure L t := by
  let U := fun q : PercLib.Percolation.Bond.Config Site × PercLib.Percolation.Bond.Config Site =>
    q.1 ∪ q.2
  have hU : Measurable U := measurable_fst.union measurable_snd
  simp only [coupling, Bridge.percolationMeasure_eq_map, Measure.map_prod_map _ _
    Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig]
  rw [Measure.map_map measurable_present
    (Bridge.measurable_toBondConfig.prodMap Bridge.measurable_toBondConfig)]
  rw [show present ∘ Prod.map Bridge.toBondConfig Bridge.toBondConfig = Bridge.toBondConfig ∘ U by
    funext q e
    apply Bool.eq_iff_iff.mpr
    simp [present, U, Bridge.toBondConfig_apply]]
  rw [← Measure.map_map Bridge.measurable_toBondConfig hU,
    ← PercLib.Percolation.Bond.law_intensityProfile_add, add_tsub_cancel_of_le hst]

private theorem exterior_path (U : Finset Site) (p : Sample)
    (live : Shape → Prop) (hlive : ∀ B, live B → (B.1 : Set Site) ∈ clustersOff U p.1)
    {B E : Shape} {u v : Site} (hu : u ∈ B.1) (hv : v ∈ E.1) (hB : live B)
    (hpath : Relation.ReflTransGen (fun B E => live B ∧ live E ∧
      ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E) :
    v ∈ clusterOff U (present p) u := by
  have hout (C : Shape) (hC : live C) (x : Site) (hx : x ∈ C.1) : x ∉ U :=
    fun h => (Set.disjoint_left.mp (Auxiliary57.clustersOff_disjoint_seed U p.1 (hlive C hC))) hx h
  have hbase (C : Shape) (hC : live C) (x y : Site) (hx : x ∈ C.1) (hy : y ∈ C.1) :
      y ∈ cluster (closeAt U (present p)) x := by
    have hle : p.1 ≤ present p := fun e => by cases h : p.1 e <;> simp [present, h]
    obtain ⟨z, hz, he⟩ := hlive C hC
    have hx' : x ∈ cluster (closeAt U p.1) z := he ▸ hx
    exact cluster_mono (monotone_closeAt U hle) x (by rwa [cluster_eq_of_mem hx', ← he])
  refine ⟨hout B hB u hu, ?_⟩
  revert v
  induction hpath with
  | refl => exact fun hv => hbase B hB u _ hu hv
  | @tail C D _ hedge ih =>
    intro v hv
    obtain ⟨hC, hD, x, hx, y, hy, hxy, he⟩ := hedge
    have hnot : ¬ ∃ a ∈ U, a ∈ (s(x,y) : Sym2 Site) := by
      rintro ⟨a, ha, h⟩
      rcases Sym2.mem_iff.mp h with heq | heq
      · exact hout C hC x hx (heq ▸ ha)
      · exact hout D hD y hy (heq ▸ ha)
    have hxy' : y ∈ cluster (closeAt U (present p)) x := by
      refine Relation.ReflTransGen.single ⟨hxy, ?_⟩
      rw [closeAt, ite_eq_right hnot]
      simp [present, he]
    exact (ih hx).trans (hxy'.trans (hbase D hD y v hy hv))

theorem good_add_bad {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (U : Finset Site) (u v : Site) (live : ((Bond → Bool) × (Bond → Bool)) → Shape → Prop)
    (hlive : ∀ p B, live p B → (B.1 : Set Site) ∈ clustersOff U p.1) :
    let good := (percolationMeasure L s).prod (percolationMeasure L (t - s)) {p | ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧
      live p B ∧ live p E ∧ Relation.ReflTransGen (fun C D => live p C ∧ live p D ∧
        ∃ x ∈ C.1, ∃ y ∈ D.1, ∃ hxy : x ≠ y,
          p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E}
    good + (twoPointOff L t U u v - good) = twoPointOff L t U u v := by
  intro good
  apply add_tsub_cancel_of_le
  change coupling L s t _ ≤ percolationMeasure L t {ω | v ∈ clusterOff U ω u}
  rw [← map_present L hst,
    Measure.map_apply measurable_present (Auxiliary257.measurableSet_mem_clusterOff U u v)]
  refine measure_mono ?_
  rintro p ⟨B, E, hu, hv, hB, -, hpath⟩
  exact exterior_path U p (live p) (hlive p) hu hv hB hpath

private theorem path_row_measurable {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (n : ℕ)
    (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :
    AEMeasurable (fun ω => (∑' p : cycleTuples (n+1) ω (cluster ω 0),
      ((cluster ω 0).encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
        (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
      ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L s) := by
  let sets (p : Fin (n + 1) → Finset Site) : Fin (n + 1) → Set Site := fun i => p i
  let cost (A : Set Site) (p : Fin (n + 1) → Set Site) :=
    (A.encard : ℝ≥0∞) * ((p (Fin.last n)).encard : ℝ≥0∞) *
      (∏ i : Fin n, mergeRate L (p i.castSucc) (p i.succ)) * test p
  have hm (p : Fin (n + 1) → Finset Site) (A : Set Site) :
      MeasurableSet {ω | sets p ∈ cycleTuples (n+1) ω A} := by
    have hc (B : Set Site) : MeasurableSet {ω | B ∈ clusters ω} := by
      rw [show {ω | B ∈ clusters ω} = ⋃ x : Site, {ω | cluster ω x = B} by
        ext ω
        simp [clusters]]
      exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
    rw [show {ω | sets p ∈ cycleTuples (n+1) ω A} =
      ((⋂ i : Fin (n+1), {ω | sets p i ∈ clusters ω}) ∩
      {ω | Function.Injective (sets p) ∧ sets p 0 = A}) by
      ext ω
      simp [cycleTuples]]
    exact (MeasurableSet.iInter fun i => hc (sets p i)).inter (by
      by_cases h : Function.Injective (sets p) ∧ sets p 0 = A <;> simp [h])
  refine AEMeasurable.congr (aemeasurable_comp_cluster (F := fun ω A => (∑' p : Fin (n+1) → Finset Site,
        Set.indicator {ω | sets p ∈ cycleTuples (n+1) ω A} (fun _ => cost A (sets p)) ω) /
        (A.encard : ℝ≥0∞)) hs fun A =>
          (Measurable.tsum (fun p => measurable_const.indicator (hm p A))).div_const _) ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hs] with ω hω
  let A := cluster ω 0
  let P := {p : Fin (n+1) → Finset Site // sets p ∈ cycleTuples (n+1) ω A}
  let Q := ↥(cycleTuples (n+1) ω A)
  have hf (p : Q) (i : Fin (n+1)) : (p.1 i).Finite := by
    obtain ⟨x, hx⟩ := p.2.1 i
    rw [← hx]
    exact hω x
  let e : Q ≃ P :=
    { toFun := fun p => ⟨fun i => (hf p i).toFinset, by
        have he : sets (fun i => (hf p i).toFinset) = p.1 := funext fun i => (hf p i).coe_toFinset
        exact he.symm ▸ p.2⟩
      invFun := fun p => ⟨sets p.1, p.2⟩
      left_inv := fun p => Subtype.ext (funext fun i => (hf p i).coe_toFinset)
      right_inv := fun p => Subtype.ext (funext fun i => Finset.coe_injective (hf ⟨sets p.1, p.2⟩ i).coe_toFinset) }
  change (∑' p : Fin (n+1) → Finset Site, Set.indicator {ω' | sets p ∈ cycleTuples (n+1) ω' A}
    (fun _ => cost A (sets p)) ω) / (A.encard : ℝ≥0∞) = (∑' p : Q, cost A p.1) / _
  congr 1
  have hsum : (∑' p : Fin (n+1) → Finset Site,
      Set.indicator {ω' | sets p ∈ cycleTuples (n+1) ω' A}
        (fun _ => cost A (sets p)) ω) = ∑' p : P, cost A (sets p.1) := by
    change _ = ∑' p : ↥{p | sets p ∈ cycleTuples (n+1) ω A}, cost A (sets p.1)
    let E := {p | sets p ∈ cycleTuples (n+1) ω A}
    refine Eq.trans (tsum_congr (g := fun p =>
      Set.indicator E (fun p => cost A (sets p)) p) fun p => ?_) (tsum_subtype E _).symm
    by_cases hp : sets p ∈ cycleTuples (n+1) ω A <;> simp [E, hp]
  rw [hsum]
  exact (e.tsum_eq (fun p => cost A (sets p.1))).symm.trans (tsum_congr fun p => by
    congr 1
    exact funext fun i => (hf p i).coe_toFinset)

@[expose] noncomputable def pathMass (L : ℕ) (s : ℝ≥0) (n : ℕ)
    (test : (Fin (n+1) → Set Site) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L s (fun ω A =>
    ∑' p : cycleTuples (n+1) ω A,
      (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
        (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
    ENNReal.ofReal (cycleUnitT L s n)

theorem path_mono (L : ℕ) (s : ℝ≥0) (n : ℕ)
    {f g : (Fin (n+1) → Set Site) → ℝ≥0∞} (h : f ≤ g) :
    pathMass L s n f ≤ pathMass L s n g := by
  unfold pathMass rootBracket
  exact ENNReal.div_le_div (lintegral_mono fun _ => ENNReal.div_le_div
    (tsum_le_tsum fun p => mul_le_mul_right (h p.1) _) le_rfl) le_rfl

private theorem path_add {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (f g : (Fin (n+1) → Set Site) → ℝ≥0∞) :
    pathMass L s n (fun p => f p + g p) = pathMass L s n f + pathMass L s n g := by
  unfold pathMass rootBracket
  simp_rw [mul_add, tsum_add, ENNReal.add_div]
  rw [lintegral_add_left' (path_row_measurable hs n f), ENNReal.add_div]

theorem path_good_bound {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (full pre : (Fin (n+1) → Set Site) → Prop) (hpre : ∀ p, full p → pre p)
    (U : Set Site → ℝ) :
    pathMass L s n (fun p => if full p then ENNReal.ofReal (U (p (Fin.last n))) else 0) ≤
      pathMass L s n (fun p => if full p then 1 else 0) +
        pathMass L s n (fun p => if pre p then ENNReal.ofReal |U (p (Fin.last n)) - 1| else 0) := by
  rw [← path_add hs]
  apply path_mono
  intro p
  by_cases hp : full p
  · simp only [hp, hpre p hp, ite_true, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (U (p (Fin.last n)) - 1)])
  · simp [hp]

theorem clock_mean_value {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s < t) (hs₀ : 0 < s) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∃ b ∈ Icc s t, 1 - Real.exp (-(flowTime L t - flowTime L s)) =
      ((t : ℝ) - s) * chiReal L s * flowG L b := by
  have H (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x := by
    have hx₀ : 0 < x := (show (0 : ℝ) < s from hs₀).trans_le hx.1
    have hxs : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    have hc := chiReal_pos hxs
    have hg : 0 < flowG L x := by
      have h := Auxiliary243.flowG_pos hL (β := x.toNNReal) (by
        simpa [Real.coe_toNNReal _ hx₀.le, ← ENNReal.ofReal_coe_nnreal] using hxs)
      simpa [Real.coe_toNNReal _ hx₀.le] using h
    convert ((Auxiliary2967.chi_deriv_of_pos hg hc).hasDerivAt (Ici_mem_nhds hx₀)).inv hc.ne' using 1
    field_simp
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun y => (chiReal L y)⁻¹)
    (fun y => -flowG L y) (show (s : ℝ) < t from hst)
    (fun x hx => (H x hx).continuousAt.continuousWithinAt)
    (fun x hx => H x ⟨hx.1.le, hx.2.le⟩)
  have hx₀ : 0 ≤ x := s.coe_nonneg.trans hx.1.le
  have hsχ := chiReal_pos (L := L) (β := s)
    (by simpa using (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht)
  have htχ := chiReal_pos (L := L) (β := t) (by simpa using ht)
  have hdiff : 0 < (t : ℝ) - s := sub_pos.mpr hst
  refine ⟨x.toNNReal, ⟨?_, Real.toNNReal_le_iff_le_coe.mpr hx.2.le⟩, ?_⟩
  · exact_mod_cast (show (s : ℝ) ≤ (x.toNNReal : ℝ) from by simpa [Real.coe_toNNReal _ hx₀] using hx.1.le)
  rw [Real.coe_toNNReal _ hx₀, neg_sub, flowTime, flowTime, Real.exp_sub,
    Real.exp_log hsχ, Real.exp_log htχ]
  have he' := (eq_div_iff hdiff.ne').mp he
  calc
    _ = chiReal L s * ((chiReal L s)⁻¹ - (chiReal L t)⁻¹) := by field_simp
    _ = _ := by rw [show (chiReal L s)⁻¹ - (chiReal L t)⁻¹ =
      ((t : ℝ) - s) * flowG L x by linarith only [he']]; ring

theorem small_window_error (C : ℝ) (hC : 0 < C) :
    ∃ η > (0 : ℝ), ∀ d θ : ℝ, 0 < d → d ≤ η → Real.sqrt d ≤ θ →
      let e := C * d * Real.log (1 / d)
      0 ≤ e ∧ e ≤ θ / 16 ∧ e ≤ 4 * C * Real.sqrt d := by
  let u := (1 : ℝ) / (64 * (C + 1))
  have hu : 0 < u := by positivity
  have hu₁ : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨u ^ 4, pow_pos hu 4, ?_⟩
  intro d θ hd hdu hθ e
  have hd₁ : d ≤ 1 := hdu.trans (by simpa using pow_le_one₀ hu.le hu₁ (n := 4))
  let v := Real.sqrt (Real.sqrt d)
  have hv : 0 < v := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hd)
  have hv2 : v ^ 2 = Real.sqrt d := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hv4 : v ^ 4 = d := by
    calc
      _ = (v ^ 2) ^ 2 := by ring
      _ = d := by rw [hv2, Real.sq_sqrt hd.le]
  have hvu : v ≤ u := le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hu.le (hv4 ▸ hdu)
  have hlog : Real.log (1 / d) ≤ 4 / v := by
    have hlog' := Real.log_le_rpow_div (x := 1 / d) (ε := (1 / 4 : ℝ)) (by positivity) (by norm_num)
    have hroot : (1 / d) ^ (1 / 4 : ℝ) = v⁻¹ := by
      rw [one_div, Real.inv_rpow hd.le, show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul hd.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    rw [hroot] at hlog'
    convert hlog' using 1
    ring
  have he : e ≤ 4 * C * v * Real.sqrt d := by
    calc
      e ≤ C * d * (4 / v) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [← hv2, ← hv4]; field_simp
  have huC : 4 * C * u ≤ 1 / 16 := by
    dsimp [u]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨mul_nonneg (mul_nonneg hC.le hd.le) (Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa))),
    he.trans ?_, he.trans ?_⟩
  · calc
      _ ≤ (1 / 16 : ℝ) * Real.sqrt d := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hvu (by positivity : 0 ≤ 4 * C)).trans huC) (Real.sqrt_nonneg _)
      _ ≤ θ / 16 := by linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hvu.trans hu₁))
      (mul_nonneg (show 0 ≤ 4 * C by positivity) (Real.sqrt_nonneg d))]

theorem window_prefactor {G Gs Gm θ e r : ℝ}
    (hG : 0 < G) (hGs : 0 < Gs) (hGm : 0 < Gm) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (he : 0 ≤ e) (heθ : e ≤ θ / 16) (hs : |Gs / G - 1| ≤ e) (hm : |Gm / G - 1| ≤ e)
    (hr : r = (1 - θ) * (Gs / Gm)) :
    0 ≤ r ∧ θ / 2 ≤ 1 - r ∧ θ / 2 ≤ 1 - r * (1 + θ / 4) ∧
      Gs * Gm ≤ 2 * G ^ 2 ∧ Gs * Gm * θ / (1 - r) ≤ G ^ 2 + 12 * e * G ^ 2 / θ := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  have h₀ : e ≤ 1 / 16 := by linarith
  have hslo : (1-e) * G ≤ Gs := (le_div_iff₀ hG).mp (by linarith)
  have hshi : Gs ≤ (1+e) * G := (div_le_iff₀ hG).mp (by linarith)
  have hmlo : (1-e) * G ≤ Gm := (le_div_iff₀ hG).mp (by linarith)
  have hmhi : Gm ≤ (1+e) * G := (div_le_iff₀ hG).mp (by linarith)
  have hratio : Gs / Gm ≤ 1 + 3 * e := by
    apply (div_le_iff₀ hGm).mpr
    calc
      Gs ≤ (1+e) * G := hshi
      _ ≤ (1+3*e) * ((1-e) * G) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hG.le
        nlinarith [mul_nonneg he (show 0 ≤ 1 - 3 * e by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmlo (by positivity)
  have hr₀ : 0 ≤ r := hr ▸ mul_nonneg (by linarith) (by positivity)
  have hr₁ : r ≤ 1 - θ + 3 * e := by
    rw [hr]
    exact (mul_le_mul_of_nonneg_left hratio (by linarith)).trans (by nlinarith)
  have hgap : θ / 2 ≤ 1 - r := by linarith
  have hgapq : θ / 2 ≤ 1 - r * (1 + θ / 4) := by
    have hx := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ 1 + θ / 4 by positivity)
    nlinarith [sq_nonneg θ, mul_nonneg he (show 0 ≤ 1 - θ by linarith)]
  have hprod : Gs * Gm ≤ (1 + 3 * e) * G ^ 2 := by
    apply (mul_le_mul hshi hmhi hGm.le (by positivity)).trans
    rw [mul_mul_mul_comm, ← sq, ← sq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg G)
    nlinarith [mul_nonneg he (show 0 ≤ 1 - e by linarith)]
  have htwo : Gs * Gm ≤ 2 * G ^ 2 :=
    hprod.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  refine ⟨hr₀, hgap, hgapq, htwo, (div_le_iff₀ (by linarith)).mpr ?_⟩
  have hbase : Gs * Gm * θ - G ^ 2 * (1 - r) ≤ 6 * e * G ^ 2 := by
    have ha := mul_le_mul_of_nonneg_right hprod hθ.le
    have hb := mul_le_mul_of_nonneg_right hr₁ (sq_nonneg G)
    have hc := mul_nonneg (mul_nonneg he (sq_nonneg G)) (show 0 ≤ 1 - θ by linarith)
    nlinarith only [ha, hb, hc]
  have hsmall : 6 * e * G ^ 2 ≤ 12 * e * G ^ 2 / θ * (1 - r) := by
    calc
      _ = 12 * e * G ^ 2 / θ * (θ / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
  nlinarith only [hbase.trans hsmall]

private theorem geometric_nonneg {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal r ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
  simp_rw [← ENNReal.ofReal_pow hr]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg hr _)
    (summable_geometric_of_lt_one hr hr₁), tsum_geometric_of_lt_one hr hr₁]

theorem geometric_path_bound {r q x : ℝ} (hr : 0 ≤ r) (hq : 1 ≤ q)
    (hr₁ : r < 1) (hrq : r * q < 1) (hx : 0 ≤ x) (f g : ℕ → ℝ≥0∞)
    (hf : ∀ m, f m ≤ ENNReal.ofReal (1 + x * q ^ m))
    (hg : ∀ m, g m ≤ ENNReal.ofReal (x * q ^ m)) :
    (∑' m : ℕ, ENNReal.ofReal r ^ m * f m) ≤
        ENNReal.ofReal ((1-r)⁻¹ + x / (1-r*q)) ∧
      (∑' m : ℕ, ENNReal.ofReal r ^ m * g m) ≤ ENNReal.ofReal (x / (1-r*q)) := by
  have hq₀ : 0 ≤ q := by linarith
  have hterm (m : ℕ) :
      ENNReal.ofReal r ^ m * ENNReal.ofReal (x * q ^ m) =
        ENNReal.ofReal x * ENNReal.ofReal (r*q) ^ m := by
    rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hr, mul_pow]
    rw [mul_left_comm, ← ENNReal.ofReal_pow hq₀]
  refine ⟨(tsum_le_tsum fun m => mul_le_mul_right (hf m) _).trans_eq ?_,
    (tsum_le_tsum fun m => mul_le_mul_right (hg m) _).trans_eq ?_⟩
  · simp_rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hx (pow_nonneg hq₀ _)),
      ENNReal.ofReal_one, mul_add, mul_one, hterm]
    rw [tsum_add, ENNReal.tsum_mul_left, geometric_nonneg hr hr₁,
      geometric_nonneg (mul_nonneg hr hq₀) hrq, ← ENNReal.ofReal_mul hx,
      ← ENNReal.ofReal_add (by positivity) (by positivity), div_eq_mul_inv]
  · simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, geometric_nonneg (mul_nonneg hr hq₀) hrq,
      ← ENNReal.ofReal_mul hx, div_eq_mul_inv]

private theorem seed_config_shift (A : Finset Site) (z : Site) (p : Sample) :
    seedConfig (A.image (· + z)) (shiftConfig z p.1) (shiftConfig z p.2) =
      shiftConfig z (seedConfig A p.1 p.2) := by
  funext e
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
  rw [shiftConfig_apply_bondTranslate]
  have hmem (u : Site) : u + z ∈ A.image (· + z) ↔ u ∈ A := by simp
  have htouch : (∃ a ∈ A.image (· + z), a ∈ (bondTranslate z e).1) ↔
      ∃ a ∈ A, a ∈ e.1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [bondTranslate_mk, Sym2.mem_iff, and_or_left, exists_or, exists_eq_right, hmem]
  have hinside : (∀ x ∈ (bondTranslate z e).1, x ∈ A.image (· + z)) ↔
      ∀ x ∈ e.1, x ∈ A := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [bondTranslate_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq, hmem]
  simp only [seedConfig, htouch, hinside, shiftConfig_apply_bondTranslate]

private theorem future_prob_shift (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (z v : Site) :
    futureJoinProb L s t (A.image (· + z)) (v + z) = futureJoinProb L s t A v := by
  let μ := (percolationMeasure L t).prod (percolationMeasure L (t - s))
  let j (p : Sample) := (shiftConfig z p.1, shiftConfig z p.2)
  have hj : Measurable j := ((shiftConfig z).measurable.comp measurable_fst).prodMk
    ((shiftConfig z).measurable.comp measurable_snd)
  have hm : μ.map j = μ := by
    unfold μ
    rw [show j = Prod.map (shiftConfig z) (shiftConfig z) from rfl,
      ← Measure.map_prod_map _ _ (shiftConfig z).measurable (shiftConfig z).measurable,
      map_shiftConfig_percolationMeasure, map_shiftConfig_percolationMeasure]
  let E : Set Sample := {p | ∃ a ∈ A.image (· + z),
    v + z ∈ cluster (seedConfig (A.image (· + z)) p.1 p.2) a}
  have hE : MeasurableSet E := by
    have hE' : E = {q | v + z ∈ ⋃ a ∈ A.image (· + z),
        cluster (seedConfig (A.image (· + z)) q.1 q.2) a} := by
      ext q
      simp [E]
    exact hE' ▸ Auxiliary57.measurableSet_mem_later (A.image (· + z)) (v + z)
  change μ E = _
  nth_rw 1 [← hm]
  rw [Measure.map_apply hj hE]
  congr 1
  ext p
  change (∃ a ∈ A.image (· + z),
    v + z ∈ cluster (seedConfig (A.image (· + z)) (shiftConfig z p.1) (shiftConfig z p.2)) a) ↔ _
  rw [seed_config_shift A z p]
  simp only [Finset.mem_image, exists_exists_and_eq_and, add_mem_cluster_shiftConfig_iff]
  rfl

theorem seed_zero_shift (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (z : Site) :
    seedSpatialMoment L s t 0 (A.image (· + z)) = seedSpatialMoment L s t 0 A := by
  by_cases ha : A.Nonempty
  · rw [Auxiliary57.seedSpatialMoment_zero_eq_ratio_tsum L s t _ (ha.image _),
      Auxiliary57.seedSpatialMoment_zero_eq_ratio_tsum L s t _ ha,
      Finset.card_image_of_injective A (add_left_injective z)]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    exact tsum_congr (future_prob_shift L s t A z)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha, seedSpatialMoment]

theorem finLift_translate {R : Type*} [Zero R] (f : Finset Site → R)
    (hf : ∀ A z, f (A.image (· + z)) = f A) (z : Site) (A : Set Site) :
    finLift f ((· + z) '' A) = finLift f A := by
  by_cases ha : A.Finite
  · obtain ⟨K, rfl⟩ := ha.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe, hf]
  · have hi : ¬ ((· + z) '' A).Finite := fun h =>
      ha ((finite_image_iff (add_left_injective z).injOn).mp h)
    simp only [finLift, dite_eq_right ha, dite_eq_right hi]

theorem attach_one_shift (L : ℕ) (s : ℝ≥0) (A : Finset Site) (z : Site) :
    attachRate L s 1 (A.image (· + z)) = attachRate L s 1 A :=
  Auxiliary836.attachment_shift L s A z

theorem volumeBiased_shape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site)
    (F : Set Site → ℝ≥0∞) (hF : ∀ A, F (Auxiliary77.rep a A).1 = F A.1) :
    (∑' A, ENNReal.ofReal (weight L β a A) * F A.1) = volumeBiased L β F := by
  simp only [weight, ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hβ a _), Auxiliary77.rawWeight_test hβ]
  rw [Auxiliary214.volumeBiased_eq_tsum hβ, Auxiliary214.volumeBiased_eq_tsum hβ]
  congr 1
  funext A
  by_cases hA : A.Nonempty
  · simp only [finLift_coe, dite_eq_left hA, hF]
  · simp [Auxiliary214.wt, Finset.not_nonempty_iff_eq_empty.mp hA]

theorem contact_square_ge_one {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    1 ≤ (volumeBiasedComplex L β (fun _ A =>
      contactOperator L β (contactOperator L β (fun _ => 1)) A)).re := by
  let f : Set Site → ℂ := fun _ => 1
  let g := contactOperator L β f
  let D := finLift (attachRate L β 1)
  have hG := Auxiliary243.flowG_pos hL hβ
  have hgD (K : Set Site) : g K = (D K : ℂ) := by
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      dsimp only [g]
      rw [show D (A : Set Site) = attachRate L β 1 A from finLift_coe ..,
        ← Auxiliary75.contact_zero hL hβ A, contactOperator, contactOperator, finLift_coe, finLift_coe]
      congr 2
      funext ω
      apply tsum_congr
      intro B
      by_cases hb : B.1.Finite
      · have hn : B.1.Nonempty := by
          obtain ⟨x, _, hx⟩ := B.2
          exact ⟨x, hx ▸ mem_cluster_self _ _⟩
        simp [f, Auxiliary75.mark_zero B.1 hb hn]
      · simp [Set.Infinite.encard_eq hb]
    · simp [g, D, contactOperator, finLift, hK]
  have hf : IsCovariant 0 f := by
    intro K hK z
    change (1 : ℂ) = mFourier z 0 * 1
    rw [phase_zero, mul_one]
  have hg : IsCovariant 0 g := by
    intro K hK z
    rw [phase_zero, one_mul, hgD, hgD, show z +ᵥ K = (· + z) '' K by
      ext x
      simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
      exact exists_congr fun y => by rw [add_comm z]]
    exact congrArg (fun x : ℝ => (x : ℂ)) (finLift_translate _
      (fun A z => attach_one_shift L β A z) z K)
  have hb (K : Set Site) : ‖f K‖ ≤ 1 := by simp [f]
  have hpair := contact_pairing hL hβ hf hg hb (Auxiliary417.contactOperator_bound' hL hβ f hb)
  simp only [clusterInner, f, map_one, one_mul] at hpair
  change 1 ≤ (volumeBiasedComplex L β (fun _ A => contactOperator L β g A)).re
  rw [hpair]
  have hgSq : (fun (_ : Bond → Bool) K => conj (g K) * g K) =
      fun _ K => ((D K ^ 2 : ℝ) : ℂ) := by
    funext ω K
    simp [hgD, pow_two]
  rw [hgSq, volumeBiasedComplex_ofReal, Complex.ofReal_re,
    Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => sq_nonneg _)]
  have hD (K : Set Site) : 0 ≤ D K ∧ D K ≤ (flowG L β)⁻¹ :=
    Auxiliary49.finLift_attachRate_one_bounds hL hβ hG K
  have hmean : volumeBiased L β (fun K => ENNReal.ofReal (D K)) = 1 :=
    Auxiliary84.attachmentMean_enorm hβ hG hL (Auxiliary415.hmean_of hL hβ)
  have hsq := Auxiliary93.weighted_schwarz (Auxiliary214.wt L β)
    (fun A : Finset Site => ENNReal.ofReal (D (A : Set Site)))
  have hwt : (∑' A : Finset Site, Auxiliary214.wt L β A) = 1 := by
    simpa using (Auxiliary214.volumeBiased_eq_tsum hβ (fun _ => 1)).symm.trans (Auxiliary265.volumeBiased_one hβ)
  rw [hwt, one_mul, ← Auxiliary214.volumeBiased_eq_tsum hβ (fun K => ENNReal.ofReal (D K)),
    hmean, one_pow] at hsq
  simp_rw [← ENNReal.ofReal_pow (hD _).1] at hsq
  rw [← Auxiliary214.volumeBiased_eq_tsum hβ (fun K => ENNReal.ofReal (D K ^ 2))] at hsq
  have hfin : volumeBiased L β (fun K => ENNReal.ofReal (D K ^ 2)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((flowG L β)⁻¹ ^ 2))
      ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ volumeBiased L β (fun _ => ENNReal.ofReal ((flowG L β)⁻¹ ^ 2)) :=
        Auxiliary265.volumeBiased_mono' fun K => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (hD K).1 (hD K).2 2)
      _ = _ := by rw [show (fun _ : Set Site => ENNReal.ofReal ((flowG L β)⁻¹ ^ 2)) =
        fun _ => ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) * 1 by simp,
        volumeBiased_const_mul hβ, Auxiliary265.volumeBiased_one hβ, mul_one]
  simpa using ENNReal.toReal_mono hfin hsq

theorem scalar_series_mass_bound {S good bad : ℝ≥0∞} {mGood mBad : ℕ → ℝ≥0∞}
    {G Gs Gm θ h d e Cw Cp Cf r : ℝ}
    (hG : 0 < G) (hGs : 0 < Gs) (hGm : 0 < Gm) (hθ : 0 < θ) (hθle : θ ≤ 1)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hCw : 0 < Cw) (hCp : 0 < Cp) (hCf : 0 < Cf)
    (hr : 0 ≤ r) (hr₁ : r < 1) (hGstwice : Gs ≤ 2 * G) (hprod : Gs * Gm ≤ 2 * G ^ 2)
    (hbase : Gs * Gm * θ / (1 - r) ≤ G ^ 2 + 12 * e * G ^ 2 / θ)
    (heD : e ≤ 4 * Cw * Real.sqrt d) (hSplit : S = good + bad) :
    let q := 1 + θ / 4
    let x := 4 * Cp * Real.sqrt d / θ + Cf * (1 + h) * Real.sqrt d
    let Y := Cf * (d / θ ^ 2 + h * d / (θ * Real.sqrt G))
    let C := 1 + 48 * Cw + 16 * Cp + 8 * Cf
    let Xerr := G ^ 2 * ((1 + h) * Real.sqrt d / θ)
    let Yerr := G * (d / θ ^ 3 + h * d / (θ ^ 2 * Real.sqrt G))
    θ / 2 ≤ 1 - r*q →
    good ≤ ENNReal.ofReal (Gs * Gm * θ) * (∑' m, ENNReal.ofReal r ^ m * mGood m) →
    bad ≤ ENNReal.ofReal Gs * (∑' m, ENNReal.ofReal r ^ m * mBad m) →
    (∀ m, mGood m ≤ ENNReal.ofReal (1 + x * q ^ m)) →
    (∀ m, mBad m ≤ ENNReal.ofReal (Y * q ^ m)) →
    S.toReal ≤ G ^ 2 + (C - 1) * (Xerr + Yerr) := by
  intro q x Y C Xerr Yerr hgapq hgood hbad hMg hMb
  have hq₁ : 1 ≤ q := by dsimp [q]; linarith
  have hrq : r * q < 1 := by linarith only [hgapq, hθ]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hgSum := (geometric_path_bound hr hq₁ hr₁ hrq hx mGood (fun _ => 0) hMg
    (fun _ => bot_le)).1
  have hbSum := (geometric_path_bound hr hq₁ hr₁ hrq hY (fun _ => 0) mBad
    (fun _ => bot_le) hMb).2
  have hmassRaw : S.toReal ≤
      Gs * Gm * θ * ((1 - r)⁻¹ + x / (1 - r*q)) + Gs * (Y / (1 - r*q)) := by
    rw [hSplit]
    have hgB := hgood.trans (mul_le_mul_right hgSum _)
    have hbB := hbad.trans (mul_le_mul_right hbSum _)
    rw [← ENNReal.ofReal_mul (by positivity)] at hgB hbB
    have heB := add_le_add hgB hbB
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at heB
    have h1 : 0 < 1 - r := sub_pos.mpr hr₁
    have h2 : 0 < 1 - r*q := sub_pos.mpr hrq
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
      Gs * Gm * θ * ((1 - r)⁻¹ + x / (1 - r*q)) + Gs * (Y / (1 - r*q)))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top heB
  have hdiv (z : ℝ) (hz : 0 ≤ z) : z / (1 - r*q) ≤ 2 * z / θ := by
    exact (div_le_div_of_nonneg_left hz (by positivity : 0 < θ / 2) hgapq).trans_eq
      (by ring)
  have hXerr : 0 ≤ Xerr := by dsimp [Xerr]; positivity
  have hYerr : 0 ≤ Yerr := by dsimp [Yerr]; positivity
  have hXlo : G ^ 2 * Real.sqrt d / θ ≤ Xerr := by
    dsimp only [Xerr]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg d) (by linarith)) hθ.le)
      (sq_nonneg _)
  have hXlo' : G ^ 2 * ((1 + h) * Real.sqrt d) ≤ Xerr := by
    dsimp [Xerr]
    gcongr
    exact (le_div_iff₀ hθ).mpr (mul_le_of_le_one_right (by positivity) hθle)
  have hGoodErr : Gs * Gm * θ * (x / (1 - r*q)) ≤ (16 * Cp + 4 * Cf) * Xerr := by
    have hx' := mul_le_mul (mul_le_mul_of_nonneg_right hprod hθ.le) (hdiv x hx)
      (by positivity) (by positivity)
    refine hx'.trans ?_
    calc
      _ = 16 * Cp * (G ^ 2 * Real.sqrt d / θ) +
          4 * Cf * (G ^ 2 * ((1 + h) * Real.sqrt d)) := by dsimp [x]; field_simp; ring
      _ ≤ (16 * Cp + 4 * Cf) * Xerr := by
        rw [add_mul (16 * Cp) (4 * Cf) Xerr]
        exact add_le_add (mul_le_mul_of_nonneg_left hXlo (show 0 ≤ 16 * Cp by positivity))
          (mul_le_mul_of_nonneg_left hXlo' (show 0 ≤ 4 * Cf by positivity))
  have hBadErr : Gs * (Y / (1 - r*q)) ≤ 4 * Cf * Yerr := by
    have hy' := mul_le_mul hGstwice (hdiv Y hY) (by positivity) (by positivity)
    refine hy'.trans_eq ?_
    dsimp [Y, Yerr]
    ring
  have hMainErr : Gs * Gm * θ / (1 - r) ≤ G ^ 2 + 48 * Cw * Xerr := by
    apply hbase.trans
    apply add_le_add le_rfl
    calc
      _ = e * (12 * G ^ 2 / θ) := by ring
      _ ≤ (4 * Cw * Real.sqrt d) * (12 * G ^ 2 / θ) :=
        mul_le_mul_of_nonneg_right heD (by positivity)
      _ = 48 * Cw * (G ^ 2 * Real.sqrt d / θ) := by ring
      _ ≤ _ := by gcongr
  refine hmassRaw.trans ?_
  rw [mul_add, ← div_eq_mul_inv]
  dsimp [C]
  nlinarith only [hGoodErr, hBadErr, hMainErr, mul_nonneg hXerr hCf.le,
    mul_nonneg hYerr hCw.le, mul_nonneg hYerr hCp.le, mul_nonneg hYerr hCf.le]

end Auxiliary149

end Z6

end
