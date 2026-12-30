module
public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.Generator
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Mixed contact path series -/

public section
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary150
open Classical Set
private noncomputable abbrev J (L : ℕ) (A : Shape) (u : Site) := ENNReal.ofReal (attachWeight L A.1 u)
private noncomputable def terminal {n : ℕ} (L : ℕ) (b c : ℝ≥0) (ok : Bool) (B : Fin (n + 1) → Shape) (C : Shape) (v : Site) : ℝ≥0∞ := if ok then
    let t := ((c - b : ℝ≥0) : ℝ≥0∞) * mergeRate L (last B).1 C.1
    ENNReal.ofReal (1 - Real.exp (-t.toReal)) / t
  else futureJoinProb L b c (last B).1 v
private noncomputable def pathUpper {n : ℕ} (L : ℕ) (b c : ℝ≥0) (ok : Bool) (good : Shape → Prop) (A C : Shape) (u v : Site) (B : Fin (n + 1) → Shape) : ℝ≥0∞ :=
  if eligible ok (A.1 ∪ C.1) good u v B then J L A u * (((c - b : ℝ≥0) : ℝ≥0∞) ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1) *
      percolationMeasure L b (atom ∅ A ∩ pathAtoms ∅ B) * percolationMeasure L c (atom (pathUnion B) C) * J L C v * terminal L b c ok B C v else 0
private noncomputable def partProb (L : ℕ) (b c : ℝ≥0) (ok : Bool) (good : Shape → Prop) (A C : Shape) (u v : Site) : ℝ≥0∞ := if ok then law L b c (goodJoin (A.1 ∪ C.1) good u v)
  else twoPointOff L c (A.1 ∪ C.1) u v - law L b c (goodJoin (A.1 ∪ C.1) good u v)
private theorem terminal_bound {n : ℕ} (L : ℕ) {b c : ℝ≥0} (hbc : b < c) (ok : Bool) (B : Fin (n + 1) → Shape) (C : Shape) (U : Finset Site) (v : Site)
    (hv : ok = true → v ∈ (last B).1) : Auxiliary93.closedFactor L (c - b) (pathUnion B) (C.1 : Set Site) *
      J L C v * law L b c (tailEvent ok U v B) ≤ J L C v * terminal L b c ok B C v := by
  cases ok
  · have hx : Auxiliary93.closedFactor L (c - b) (pathUnion B) (C.1 : Set Site) ≤ 1 := by
      rw [Auxiliary93.closedFactor, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _)) ENNReal.toReal_nonneg))
    exact (mul_le_mul' (mul_le_mul' hx le_rfl) le_rfl).trans
      (by simpa [terminal, tailEvent] using mul_le_mul' (show J L C v ≤ J L C v from le_rfl) (suffix_le L hbc.le (last B).1 (removed U B) v))
  · simp only [terminal, tailEvent, ite_true, measure_univ, mul_one]
    let db : ℝ≥0∞ := ((c - b : ℝ≥0) : ℝ≥0∞)
    let W := mergeRate L (last B).1 C.1
    have hJ : J L C v ≤ W := by
      rw [show W = mergeRate L C.1 (last B).1 from Auxiliary45.mergeRate_symm .., Auxiliary49.mergeRate_finite_left]
      exact le_tsum (fun a : ((last B).1 : Set Site) => J L C a) ⟨v, hv rfl⟩
    have hw : W ≠ ⊤ := (Auxiliary57.mergeRate_lt_top L (last B).1 C.1).ne
    by_cases hz : W = 0
    · simp [le_antisymm (hJ.trans_eq hz) zero_le]
    have hd : db ≠ 0 := by simp [db, tsub_eq_zero_iff_le, hbc.not_ge]
    have hfin : db * W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hw
    have hmon : W ≤ mergeRate L (pathUnion B) C.1 := by
      dsimp only [W]
      rw [Auxiliary45.mergeRate_symm L ((last B).1 : Set Site), Auxiliary45.mergeRate_symm L (pathUnion B : Set Site)]
      apply Auxiliary2966.mergeRate_mono
      exact fun _ hx => mem_pathUnion.mpr ⟨Fin.last n, hx⟩
    have hmon' := ENNReal.toReal_mono (Auxiliary57.mergeRate_lt_top L (pathUnion B) C.1).ne hmon
    have ht : Auxiliary93.closedFactor L (c - b) (pathUnion B) (C.1 : Set Site) ≤ ENNReal.ofReal (1 - Real.exp (-(db * W).toReal)) / (db * W) := by
      rw [Auxiliary93.closedFactor, ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hd hz)) (Or.inl hfin)]
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      let t := (db * W).toReal
      have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
      have harg : -((c - b : ℝ≥0) : ℝ) * (mergeRate L (pathUnion B) C.1).toReal ≤ -t := by
        simp only [t, ENNReal.toReal_mul, db, ENNReal.coe_toReal, neg_mul]
        gcongr
      calc
        _ ≤ Real.exp (-t) * t := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) ht0
        _ ≤ 1 - Real.exp (-t) := by
          have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
          nlinarith only [hh]
    exact (mul_le_mul' ht le_rfl).trans_eq (mul_comm ..)
private theorem fixed_incidence (L : ℕ) (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (good : Shape → Prop) (ok : Bool)
    (A C : Shape) (u v : Site) : percolationMeasure L b (atom ∅ A) * percolationMeasure L c (atom ∅ C) * J L A u * J L C v * partProb L b c ok good A C u v ≤
        ∑' n, ∑' B : Fin (n + 1) → Shape, pathUpper L b c ok good A C u v B := by
  let U := A.1 ∪ C.1
  let E := if ok then goodJoin U good u v else joined U u v \ goodJoin U good u v
  have he : partProb L b c ok good A C u v = law L b c E := by
    cases ok
    · simp only [partProb, Bool.false_eq_true, ite_false, E]
      rw [measure_sdiff (goodJoin_subset ..) (goodJoin_measurable ..).nullMeasurableSet (measure_ne_top _ _), joined_measure L hbc.le]
    · rfl
  let event (n : ℕ) (B : Fin (n + 1) → Shape) := if eligible ok U good u v B then (pathAtoms U B ×ˢ pathContacts B) ∩ tailEvent ok U v B else ∅
  have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbc.le).trans_lt hc
  have hfin : ∀ᵐ q ∂law L b c, ∀ x, (cluster q.1 x).Finite := (measurePreserving_fst (μ := percolationMeasure L b)
      (ν := percolationMeasure L (c - b))).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite hb)
  have hcover : law L b c E ≤ ∑' n, ∑' B, law L b c (event n B) := (measure_mono_ae (hfin.mono fun q hq hE => by
      obtain ⟨n, B, hB, hp⟩ := path_cover hq ok hE
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨B, by simpa [event, hB] using hp⟩⟩)).trans
      ((measure_iUnion_le _).trans (tsum_le_tsum fun _ => measure_iUnion_le _))
  rw [he]
  refine (mul_le_mul' le_rfl hcover).trans ?_
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => tsum_le_tsum fun B => ?_
  unfold event pathUpper
  split_ifs with he'
  · by_cases hd : Pairwise (Function.onFun Disjoint fun i => (B i).1)
    · have htm : MeasurableSet (tailEvent ok U v B) := by cases ok <;> simp [tailEvent, suffix_measurable]
      rw [expose_path L b c U B htm (tail_determined ok U v hd)]
      have hE := exposure_le L hL hbc.le A C B he'.2.1
      have hV : ok = true → v ∈ (last B).1 := by
        rintro rfl
        exact (show good (last B) ∧ v ∈ (last B).1 from he'.2.2.2.2).2
      calc
        _ = (percolationMeasure L b (atom ∅ A) * percolationMeasure L c (atom ∅ C) * percolationMeasure L b (pathAtoms U B)) * percolationMeasure L (c - b) (pathContacts B) *
             (J L A u * (J L C v * law L b c (tailEvent ok U v B))) := by ac_rfl
        _ ≤ _ := by
          refine (mul_le_mul' (mul_le_mul' hE (pathContacts_le L _ hd)) le_rfl).trans ?_
          calc
            _ = (J L A u * (((c-b : ℝ≥0) : ℝ≥0∞) ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1) *
                percolationMeasure L b (atom ∅ A ∩ pathAtoms ∅ B) * percolationMeasure L c (atom (pathUnion B) C)) *
                (Auxiliary93.closedFactor L (c - b) (pathUnion B) (C.1 : Set Site) * J L C v * law L b c (tailEvent ok U v B)) := by ac_rfl
            _ ≤ _ := by
              calc
                _ ≤ _ := mul_le_mul' le_rfl (terminal_bound L hbc ok B C U v hV)
                _ = _ := by ac_rfl
    · have hem : pathAtoms U B = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ h => hd (atoms_disjoint h he'.1)
      simp [hem]
  · simp
private theorem part_shift (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (L : ℕ) (b c : ℝ≥0) (ok : Bool) (good : Shape → Prop)
    (hg : ∀ A z, good (shiftShape A z) ↔ good A) (A C : Shape) (u v z : Site) : partProb L b c ok good (shiftShape A z) (shiftShape C z) (u + z) (v + z) =
      partProb L b c ok good A C u v := by
  let e := (shiftConfig z).prodCongr (shiftConfig z)
  have hp : MeasurePreserving e (law L b c) (law L b c) := (measurePreserving_shiftConfig L b z).prod (measurePreserving_shiftConfig L (c - b) z)
  have hU : (shiftShape A z).1 ∪ (shiftShape C z).1 = (A.1 ∪ C.1).map (Equiv.addRight z).toEmbedding := by simp [hS, Finset.map_union]
  have hh : law L b c (goodJoin ((A.1 ∪ C.1).map (Equiv.addRight z).toEmbedding) good (u + z) (v + z)) = law L b c (goodJoin (A.1 ∪ C.1) good u v) := by
    rw [← hp.measure_preimage_emb e.measurableEmbedding]
    congr 1
    ext q
    exact good_shift shiftShape hS (A.1 ∪ C.1) good hg u v z q
  simp only [partProb, hU, Auxiliary77.off_shift, hh]
private theorem terminal_good_sum {n : ℕ} (L : ℕ) {b c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (B : Fin (n + 1) → Shape) :
    (∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L c (atom (pathUnion B) C) * ∑' v : Site, if v ∈ (last B).1 then J L C v * terminal L b c true B C v else 0) ≤
      (∫⁻ ω, ∑' C : clustersOff (last B).1 ω, ((C : Set Site).encard : ℝ≥0∞) * hitMass L b c (last B) C ∂percolationMeasure L c) / ((c - b : ℝ≥0) : ℝ≥0∞) := by
  let S := last B
  let H := pathUnion B
  let f := hitMass L b c S
  let t : ℝ≥0∞ := ((c - b : ℝ≥0) : ℝ≥0∞)
  have hpoint (C : Shape) : (∑' v : Site, if v ∈ S.1 then J L C v * terminal L b c true B C v else 0) = f C.1 / t := by
    let W := mergeRate L S.1 C.1
    have hs := tsum_subtype (S.1 : Set Site) (fun v => J L C v * terminal L b c true B C v)
    simp only [Set.indicator_apply, Finset.mem_coe] at hs
    rw [← hs]
    simp only [terminal, ite_true, ENNReal.tsum_mul_right]
    dsimp only [J]
    rw [← Auxiliary49.mergeRate_finite_left, Auxiliary45.mergeRate_symm L (C.1 : Set Site) S.1]
    have hfC : f C.1 = ENNReal.ofReal (1 - Real.exp (-(t * W).toReal)) := by simp only [f, hitMass, t, W, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [← hfC]
    change W * (f C.1 / (t * W)) = f C.1 / t
    by_cases hw : W = 0
    · have hz : mergeRate L S.1 C.1 = 0 := hw
      simp [hz, f, hitMass, t]
    calc
      _ = (f C.1 * W) / (t * W) := by simp only [div_eq_mul_inv]; ac_rfl
      _ = _ := ENNReal.mul_div_mul_right _ _ hw (Auxiliary57.mergeRate_lt_top L S.1 C.1).ne
  change (∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L c (atom H C) * ∑' v : Site, if v ∈ S.1 then J L C v * terminal L b c true B C v else 0) ≤ _ / t
  simp_rw [hpoint, ← mul_div_assoc, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have hs : S.1 ⊆ H := fun _ h => mem_pathUnion.mpr ⟨Fin.last n, h⟩
  have hf : f ∅ = 0 := by simp [f, hitMass, mergeRate]
  refine mul_le_mul' ?_ le_rfl
  rw [exterior_atoms hc H f]
  exact lintegral_mono fun ω => by
    rw [exterior_as_sites H ω hf, exterior_as_sites S.1 ω hf]
    exact tsum_le_tsum fun x => hitMass_mono L b c S (Auxiliary274.clusterOff_mono hs ω x)
private theorem endpoint_weight_le (L : ℕ) (hL : 1 ≤ L) {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (H : Finset Site) (v : Site) :
    (∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L c (atom H C) * J L C v) ≤ susceptibility L c := by
  have hj (C : Shape) : J L C v = mergeRate L ({v} : Finset Site) C.1 := by
    rw [Auxiliary45.mergeRate_symm L (({v} : Finset Site) : Set Site) (C.1 : Set Site), Auxiliary49.mergeRate_finite_left]
    simp
  simp_rw [hj, exterior_atoms hc H]
  let a := fun x : Site => ENNReal.ofReal (attachWeight L {v} x)
  calc
    _ = ∫⁻ ω, ∑' x, a x * ((clusterOff H ω x).encard : ℝ≥0∞) ∂percolationMeasure L c := by
      apply lintegral_congr
      intro ω
      simp_rw [Auxiliary49.mergeRate_finite_left]
      simpa only [ENNReal.tsum_set_const, mul_one, one_mul, mul_comm] using Auxiliary257.tsum_clustersOff_eq H ω a (fun _ => 1)
    _ ≤ _ := by
      have hm (x : Site) : Measurable (fun ω : Config => ((clusterOff H ω x).encard : ℝ≥0∞)) := Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' H x)
      rw [lintegral_tsum (fun x => ((hm x).const_mul _).aemeasurable), ← one_mul (susceptibility L c), ← (show ∑' x, a x = 1 by simpa [a] using Auxiliary243.weight_sum hL {v}),
        ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      by_cases hx : x ∈ H
      · simp [clusterOff_of_mem hx]
      · exact mul_le_mul' le_rfl (by simpa only [offMoment, pow_one] using
          Auxiliary45.offMoment_one_le_susceptibility L c H x hx)
private theorem weighted_shapes {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (rep : Shape → Shape) (f : Shape → ℝ≥0∞) :
    let w (A : Shape) := (volumeBiased L b (finLift fun C => if h : C.Nonempty then if rep ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    (∑' A : Shape, ENNReal.ofReal (w A) * f A) =
      ∑' A : RootShape, (A.1.card : ℝ≥0∞) * percolationMeasure L b (atom ∅ (rootShape A)) * f (rep (rootShape A)) / susceptibility L b := by
  intro w
  let Q (g : Shape → ℝ≥0∞) : Finset Site → ℝ≥0∞ := fun C =>
    if h : C.Nonempty then g (rep ⟨C,h⟩) else 0
  let W (A : Shape) := volumeBiased L b (finLift (Q fun B => if B = A then 1 else 0))
  have hf (g : Shape → ℝ≥0∞) : (∑' A : Shape, W A * g A) = volumeBiased L b (finLift (Q g)) := by
    simp only [W, volumeBiased_eq_tsum hb, finLift_coe, div_eq_mul_inv]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun C => ?_
    by_cases hC : C.Nonempty
    · simp only [Q, dite_eq_left hC]
      rw [tsum_eq_single (rep ⟨C,hC⟩)]
      · simp only [ite_true, mul_one]; ac_rfl
      · intro A hA
        simp [Ne.symm hA]
    · simp [Q, hC]
  have hfin (A) : W A ≠ ⊤ := by
    have h := le_tsum (fun A => W A * (1 : ℝ≥0∞)) A
    rw [hf] at h
    have hu : volumeBiased L b (finLift (Q fun _ => 1)) ≤ 1 := by
      rw [volumeBiased, ENNReal.div_le_iff_le_mul (Or.inl (zero_lt_one.trans_le (one_le_susceptibility L b)).ne') (Or.inl (susceptibility_lt_top hb).ne), one_mul]
      exact lintegral_mono fun ω => mul_le_of_le_one_right' (by
        unfold finLift Q
        split_ifs <;> simp)
    exact ((by simpa using h.trans hu : W A ≤ 1).trans_lt ENNReal.one_lt_top).ne
  change (∑' A : Shape, ENNReal.ofReal (W A).toReal * f A) = _
  simp_rw [ENNReal.ofReal_toReal (hfin _)]
  rw [hf, volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← tsum_subtype_eq_of_support_subset (s := {A : Finset Site | 0 ∈ A})]
  · refine tsum_congr fun A => ?_
    rw [Auxiliary93.rootProb_eq, ite_eq_left (show (0 : Site) ∈ A.1 from A.2), finLift_coe]
    simp only [Q, dite_eq_left (rootShape A).2]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
    ac_rfl
  · intro A hA
    by_contra hn
    have hh : ¬ (0 : Site) ∈ A := hn
    exact hA (by simp [Auxiliary93.rootProb_eq, hh])
private theorem rooted_translations (shiftShape : Shape → Site → Shape) (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).1 = A.1.map (Equiv.addRight z).toEmbedding)
    (f : Shape → ℝ≥0∞) : (∑' A : RootShape, ∑' z : Site, f (shiftShape (rootShape A) z)) = ∑' A : Shape, (A.1.card : ℝ≥0∞) * f A := by
  let e : (RootShape × Site) ≃ (Σ A : Shape, A.1) := ⟨fun p => ⟨shiftShape (rootShape p.1) p.2, ⟨p.2, by
      simpa only [zero_add] using (shift_mem shiftShape hS (rootShape p.1) 0 p.2).mpr p.1.2⟩⟩, fun p => (⟨(shiftShape p.1 (-(p.2 : Site))).1, by
        simpa only [add_neg_cancel] using (shift_mem shiftShape hS p.1 p.2 (-(p.2 : Site))).mpr p.2.2⟩, p.2), fun p => by
       apply Prod.ext
       · apply Subtype.ext
         change (shiftShape (shiftShape (rootShape p.1) p.2) (-p.2)).1 = p.1.1
         rw [shift_add shiftShape hS, add_neg_cancel, shift_zero shiftShape hS]
       · rfl, fun p => Sigma.subtype_ext (by
          change shiftShape (shiftShape p.1 (-(p.2 : Site))) p.2 = p.1
          rw [shift_add shiftShape hS, neg_add_cancel, shift_zero shiftShape hS]) rfl⟩
  rw [← tsum_prod]
  change (∑' p, f (e p).1) = _
  rw [e.tsum_eq (fun p : Σ A : Shape, A.1 => f p.1), tsum_sigma']
  exact tsum_congr fun A => by rw [tsum_fintype]; simp [nsmul_eq_mul]
private theorem bracket_paths {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (test : (Fin (n + 1 + 1) → Set Site) → ℝ≥0∞) :
    rootBracket L b (fun ω A => ∑' p : cycleTuples (n + 1 + 1) ω A, (A.encard : ℝ≥0∞) * ((p.1 (Fin.last (n+1))).encard : ℝ≥0∞) *
          (∏ i : Fin (n+1), mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) = ∑' A : RootShape, ∑' B : Fin (n + 1) → Shape,
        (if Function.Injective (sets (rootShape A) B) then percolationMeasure L b (atom ∅ (rootShape A) ∩ pathAtoms ∅ B) else 0) * ((last B).1.card : ℝ≥0∞) *
        (∏ i : Fin (n+1), mergeRate L (sets (rootShape A) B i.castSucc) (sets (rootShape A) B i.succ)) * test (sets (rootShape A) B) := by
  let I := RootShape × (Fin (n+1) → Shape)
  let E (p : I) := {_ω : Config | Function.Injective (sets (rootShape p.1) p.2)} ∩ (atom ∅ (rootShape p.1) ∩ pathAtoms ∅ p.2)
  let G (P : Fin (n+1+1) → Set Site) := ((P (Fin.last (n+1))).encard : ℝ≥0∞) * ((∏ i : Fin (n+1), mergeRate L (P i.castSucc) (P i.succ)) * test P)
  let W (p : I) := G (sets (rootShape p.1) p.2)
  have hm (p : I) : MeasurableSet (E p) := (MeasurableSet.const _).inter ((atom_measurable _ _).inter (pathAtoms_measurable _ _))
  unfold rootBracket
  rw [lintegral_congr_ae (g := fun ω => ∑' p : I, (E p).indicator (fun _ => W p) ω) ?_, lintegral_tsum fun p : I => (measurable_const.indicator (hm p)).aemeasurable]
  · rw [tsum_prod (f := fun A B => ∫⁻ ω, (E (A,B)).indicator (fun _ => W (A,B)) ω ∂percolationMeasure L b)]
    refine tsum_congr fun A => tsum_congr fun B => ?_
    rw [lintegral_indicator_const (hm (A,B))]
    by_cases hi : Function.Injective (sets (rootShape A) B)
    · simp only [E, hi, ite_true, Set.ofPred_true, Set.univ_inter, W, G, sets, last, Fin.cons_last, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      ac_rfl
    · simp only [E, hi, ite_false, Set.ofPred_false, Set.empty_inter, measure_empty, zero_mul, mul_zero]
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hfin
  have hcard0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have hcard : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hfin 0))
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  rw [mul_comm, ENNReal.mul_div_cancel_right hcard0 hcard]
  let Z := {p : I | ω ∈ E p}
  let e : Z ≃ cycleTuples (n+1+1) ω (cluster ω 0) := path_equiv ω n hfin
  calc
    _ = ∑' p : Z, W p := (e.tsum_eq fun p => G p.1).symm
    _ = _ := by
      rw [tsum_subtype]
      refine tsum_congr fun p => ?_
      by_cases h : ω ∈ E p <;> simp [h, Z]
private theorem outer_reroot {L : ℕ} {b c : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (S : Shape → Site → Shape) (hS : ∀ (A : Shape) (z : Site), (S A z).1 = A.1.map (Equiv.addRight z).toEmbedding) (anchor : Shape → Site) (f : Shape → Shape → ℝ≥0∞)
    (hf : ∀ A C z, f (S A z) (S C z) = f A C) : let w (a : ℝ≥0) (A : Shape) := (volumeBiased L a (finLift fun C =>
      if h : C.Nonempty then if S ⟨C, h⟩ (-anchor ⟨C,h⟩) = A then 1 else 0 else 0)).toReal
    (∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w b A * w c C) * (∑' z, f A (S C z)) /
        ENNReal.ofReal (chiReal L c * A.1.card * C.1.card)) = (susceptibility L b * susceptibility L c ^ 2)⁻¹ * ∑' A : RootShape, ∑' C : Shape, (C.1.card : ℝ≥0∞) *
          percolationMeasure L b (atom ∅ (rootShape A)) * percolationMeasure L c (atom ∅ C) * f (rootShape A) C := by
  intro w
  let R (A : Shape) := S A (-anchor A)
  let Z (A C : Shape) := (∑' z, f A (S C z)) / ENNReal.ofReal (chiReal L c * A.1.card * C.1.card)
  have hZ (A C : Shape) (z v : Site) : Z (S A z) (S C v) = Z A C := by
    unfold Z
    simp only [hS, Finset.card_map]
    congr 1
    rw [← (Equiv.addRight (z - v)).tsum_eq]
    refine tsum_congr fun x => ?_
    change f (S A z) (S (S C v) (x + (z-v))) = _
    rw [shift_add S hS, show v + (x + (z-v)) = x + z by abel, ← shift_add S hS, hf]
  have hw (a : ℝ≥0) (A : Shape) : 0 ≤ w a A := ENNReal.toReal_nonneg
  trans (∑' A, ENNReal.ofReal (w b A) * ∑' C, ENNReal.ofReal (w c C) * Z A C)
  · refine tsum_congr fun A => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun C => ?_
    rw [ENNReal.ofReal_mul (hw b A), mul_assoc, mul_div_assoc, mul_div_assoc]
  have hLeft := weighted_shapes hb R (fun A => ∑' C, ENNReal.ofReal (w c C) * Z A C)
  change (∑' A, ENNReal.ofReal (w b A) * ∑' C, ENNReal.ofReal (w c C) * Z A C) = _
  rw [hLeft]
  have hRight (A : Shape) : (∑' C, ENNReal.ofReal (w c C) * Z A C) = _ := weighted_shapes hc R (Z A)
  simp_rw [hRight]
  have hrep (A C : RootShape) : Z (R (rootShape A)) (R (rootShape C)) = Z (rootShape A) (rootShape C) := hZ .. 
  simp_rw [hrep]
  have hχ : ENNReal.ofReal (chiReal L c) = susceptibility L c := by rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hc).ne]
  let p (a : ℝ≥0) (A : Shape) := percolationMeasure L a (atom ∅ A)
  have hcoef (A C : RootShape) : (↑A.1.card : ℝ≥0∞) * p b (rootShape A) * ((C.1.card : ℝ≥0∞) * p c (rootShape C) * Z (rootShape A) (rootShape C) / susceptibility L c) /
      susceptibility L b = (susceptibility L b * susceptibility L c ^ 2)⁻¹ * (p b (rootShape A) * p c (rootShape C) * ∑' z, f (rootShape A) (S (rootShape C) z)) := by
    have hχc : 0 ≤ chiReal L c := (chiReal_pos (by simpa using hc)).le
    have hInv {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
    have hA : (A.1.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0, A.2⟩).ne'
    have hC : (C.1.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0, C.2⟩).ne'
    simp only [Z, ENNReal.ofReal_mul hχc, ENNReal.ofReal_mul (mul_nonneg hχc (Nat.cast_nonneg _)), ENNReal.ofReal_natCast, hχ, div_eq_mul_inv, pow_two]
    have hbfin := (susceptibility_lt_top hb).ne
    have hcfin := (susceptibility_lt_top hc).ne
    have ha := ENNReal.natCast_ne_top A.1.card
    have hd := ENNReal.natCast_ne_top C.1.card
    rw [hInv (ENNReal.mul_ne_top hcfin ha) hd, hInv hcfin ha, hInv hbfin (ENNReal.mul_ne_top hcfin hcfin), hInv hcfin hcfin]
    calc
      _ = ((A.1.card : ℝ≥0∞) * (A.1.card : ℝ≥0∞)⁻¹) * ((C.1.card : ℝ≥0∞) * (C.1.card : ℝ≥0∞)⁻¹) * ((susceptibility L b)⁻¹ * ((susceptibility L c)⁻¹ * (susceptibility L c)⁻¹) *
          (p b (rootShape A) * p c (rootShape C) * ∑' z, f (rootShape A) (S (rootShape C) z))) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hA (ENNReal.natCast_ne_top _), ENNReal.mul_inv_cancel hC (ENNReal.natCast_ne_top _)]; simp
  have hsum (A : RootShape) : (A.1.card : ℝ≥0∞) * p b (rootShape A) * (∑' C : RootShape, (C.1.card : ℝ≥0∞) * p c (rootShape C) * Z (rootShape A) (rootShape C) /
        susceptibility L c) / susceptibility L b = ∑' C : RootShape, (susceptibility L b * susceptibility L c ^ 2)⁻¹ *
        (p b (rootShape A) * p c (rootShape C) * ∑' z, f (rootShape A) (S (rootShape C) z)) := by
    conv_lhs => rw [div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun C => hcoef A C
  change (∑' A : RootShape, (A.1.card : ℝ≥0∞) * p b (rootShape A) * (∑' C : RootShape, (C.1.card : ℝ≥0∞) * p c (rootShape C) * Z (rootShape A) (rootShape C) /
      susceptibility L c) / susceptibility L b) = _
  simp only [hsum, ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun A => ?_
  have hp (C : RootShape) (z : Site) : p c (S (rootShape C) z) = p c (rootShape C) := by
    change Auxiliary93.shapeProb L c ∅ (S (rootShape C) z).1 = Auxiliary93.shapeProb L c ∅ C.1
    have hmap : (S (rootShape C) z).1 = C.1.image (· + z) := by ext x; simp [hS]
    rw [hmap]
    simpa only [Finset.image_empty] using Auxiliary93.shapeProb_shift L c ∅ C.1 z
  simp_rw [← ENNReal.tsum_mul_left]
  calc
    _ = ∑' C : RootShape, ∑' z : Site, p b (rootShape A) * p c (S (rootShape C) z) * f (rootShape A) (S (rootShape C) z) := by simp_rw [hp]
    _ = _ := (rooted_translations S hS (fun C => p b (rootShape A) * p c C * f (rootShape A) C)).trans (tsum_congr fun _ => by dsimp only [p]; ac_rfl)
private def pathTest {n : ℕ} (ok : Bool) (good : Set Site → Prop) (p : Fin (n + 1 + 1) → Set Site) : Prop := (∀ i : Fin n, good (p i.castSucc.succ)) ∧
    if ok then good (p (Fin.last (n + 1))) else ¬ good (p (Fin.last (n + 1)))
private noncomputable def endSum {n : ℕ} (L : ℕ) (b c : ℝ≥0) (ok : Bool) (B : Fin (n+1) → Shape) : ℝ≥0∞ :=
  ∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L c (atom (pathUnion B) C) * ∑' v : Site, if ok = true → v ∈ (last B).1 then J L C v * terminal L b c ok B C v else 0
private theorem row_contraction {n : ℕ} (L : ℕ) (b c : ℝ≥0) (ok : Bool) (g : Set Site → Prop) (A : RootShape) (B : Fin (n+1) → Shape) (α : ℝ≥0∞) (F : Set Site → ℝ≥0∞)
    (hEnd : endSum L b c ok B ≤ α * (last B).1.card * F (last B).1) : (∑' C : Shape, ∑' u : Site, ∑' v : Site, (C.1.card : ℝ≥0∞) *
        pathUpper L b c ok (fun C => g C.1) (rootShape A) C u v B) ≤ ((c-b : ℝ≥0) : ℝ≥0∞)^n * α * ((if Function.Injective (sets (rootShape A) B) then
            percolationMeasure L b (atom ∅ (rootShape A) ∩ pathAtoms ∅ B) else 0) * (last B).1.card *
          (∏ i : Fin (n+1), mergeRate L (sets (rootShape A) B i.castSucc) (sets (rootShape A) B i.succ)) * if pathTest ok g (sets (rootShape A) B) then F (last B).1 else 0) := by
  let P := sets (rootShape A) B
  let W := (((c-b : ℝ≥0) : ℝ≥0∞)^n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1) * percolationMeasure L b (atom ∅ (rootShape A) ∩ pathAtoms ∅ B)
  have hm (C : Shape) (u v : Site) (h : eligible ok (A.1 ∪ C.1) (fun C => g C.1) u v B) :
      Function.Injective P ∧ pathTest ok g P ∧ (ok = true → v ∈ (last B).1) := by
    refine ⟨?_, ⟨h.2.2.2.1, ?_⟩, ?_⟩
    · dsimp only [P, sets]
      apply Fin.cons_injective_of_injective
      · rintro ⟨i, hi⟩
        have he : (B i).1 = A.1 := Finset.coe_injective hi
        exact Finset.disjoint_left.mp h.2.1 (mem_pathUnion.mpr ⟨i, he.symm ▸ A.2⟩) (Finset.mem_union_left _ A.2)
      · exact fun _ _ he => h.1 (Subtype.ext (Finset.coe_injective he))
    · cases ok
      · exact h.2.2.2.2
      · exact (show g (last B).1 ∧ _ from h.2.2.2.2).1
    · rintro rfl
      exact (show g (last B).1 ∧ _ from h.2.2.2.2).2
  change _ ≤ _ * _ * ((if Function.Injective P then _ else _) * _ * _ * (if pathTest ok g P then _ else _))
  by_cases hi : Function.Injective P ∧ pathTest ok g P
  · rw [ite_eq_left hi.1, ite_eq_left hi.2]
    have hu : (∑' u : Site, if u ∈ (B 0).1 then J L (rootShape A) u else 0) = mergeRate L A.1 (B 0).1 := by
      rw [Auxiliary49.mergeRate_finite_left]
      simpa only [Set.indicator_apply, Finset.mem_coe] using (tsum_subtype ((B 0).1 : Set Site) (fun u => J L (rootShape A) u)).symm
    calc
      _ ≤ ∑' C : Shape, ∑' u : Site, ∑' v : Site, W * (if u ∈ (B 0).1 then J L (rootShape A) u else 0) * ((C.1.card : ℝ≥0∞) * percolationMeasure L c (atom (pathUnion B) C) *
            (if ok = true → v ∈ (last B).1 then J L C v * terminal L b c ok B C v else 0)) := by
        refine tsum_le_tsum fun C => tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
        by_cases h : eligible ok (A.1 ∪ C.1) (fun C => g C.1) u v B
        · rw [pathUpper, ite_eq_left h, ite_eq_left h.2.2.1, ite_eq_left (hm C u v h).2.2]
          exact le_of_eq (by dsimp only [W]; ac_rfl)
        · rw [pathUpper, ite_eq_right h, mul_zero]
          exact zero_le
      _ = W * mergeRate L A.1 (B 0).1 * endSum L b c ok B := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hu, endSum, mul_assoc]
      _ ≤ _ := (mul_le_mul' le_rfl hEnd).trans_eq (by
        rw [Fin.prod_univ_succ]
        simp only [sets, Fin.cons_succ, W, mul_assoc]
        ac_rfl)
  · have hz (C u v) : pathUpper L b c ok (fun C => g C.1) (rootShape A) C u v B = 0 := ite_eq_right fun h => hi ⟨(hm C u v h).1, (hm C u v h).2.1⟩
    simp only [hz, mul_zero, tsum_zero, zero_le]
private theorem contract_series {L : ℕ} {b c : ℝ≥0} (hL : 1 ≤ L) (hbc : b < c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (ok : Bool) (g : Set Site → Prop)
    (α : ℝ≥0∞) (F : Set Site → ℝ≥0∞) (hEnd : ∀ n (B : Fin (n+1) → Shape), endSum L b c ok B ≤ α * (last B).1.card * F (last B).1) :
    (∑' A : RootShape, ∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L b (atom ∅ (rootShape A)) * percolationMeasure L c (atom ∅ C) * ∑' u : Site, ∑' v : Site,
        J L (rootShape A) u * J L C v * partProb L b c ok (fun C => g C.1) (rootShape A) C u v) ≤ α * ∑' n : ℕ, (((c-b : ℝ≥0) : ℝ≥0∞)^n) *
        rootBracket L b (fun ω A => ∑' p : cycleTuples (n + 1 + 1) ω A, (A.encard : ℝ≥0∞) * ((p.1 (Fin.last (n+1))).encard : ℝ≥0∞) *
            (∏ i : Fin (n+1), mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * if pathTest ok g p.1 then F (p.1 (Fin.last (n+1))) else 0) := by
  let I := Σ n : ℕ, Fin (n+1) → Shape
  let f (A : RootShape) (C : Shape) (u v : Site) (p : I) := (C.1.card : ℝ≥0∞) * pathUpper L b c ok (fun C => g C.1) (rootShape A) C u v p.2
  have hC := (ENNReal.coe_le_coe.mpr hbc.le).trans_lt hc
  calc
    _ ≤ ∑' A, ∑' C, ∑' u, ∑' v, ∑' p : I, f A C u v p := by
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => tsum_le_tsum fun C => tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
      rw [tsum_sigma']
      change _ ≤ ∑' n, ∑' B : Fin (n+1) → Shape, (C.1.card : ℝ≥0∞) * pathUpper L b c ok (fun C => g C.1) (rootShape A) C u v B
      simp only [ENNReal.tsum_mul_left]
      apply (le_of_eq ?_).trans (mul_le_mul' (show (C.1.card : ℝ≥0∞) ≤ _ from le_rfl) (fixed_incidence L hL hbc hc (fun C => g C.1) ok (rootShape A) C u v))
      ac_rfl
    _ = ∑' n, ∑' A, ∑' B, ∑' C, ∑' u, ∑' v, f A C u v ⟨n,B⟩ := by
      rw [show (∑' A : RootShape, ∑' C : Shape, ∑' u : Site, ∑' v : Site, ∑' p : I, f A C u v p) =
          ∑' p : I, ∑' A : RootShape, ∑' C : Shape, ∑' u : Site, ∑' v : Site, f A C u v p from by
        rw [tsum_comm (f := fun p A => ∑' C : Shape, ∑' u : Site, ∑' v : Site, f A C u v p)]
        refine tsum_congr fun A => ?_
        rw [tsum_comm (f := fun p C => ∑' u : Site, ∑' v : Site, f A C u v p)]
        refine tsum_congr fun C => ?_
        rw [tsum_comm (f := fun p u => ∑' v : Site, f A C u v p)]
        exact tsum_congr fun u => tsum_comm]
      rw [tsum_sigma']
      exact tsum_congr fun _ => tsum_comm
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      let T (p : Fin (n+1+1) → Set Site) := if pathTest ok g p then F (p (Fin.last (n+1))) else 0
      change _ ≤ α * ((((c-b : ℝ≥0) : ℝ≥0∞)^n) * rootBracket L b (fun ω A => ∑' p : cycleTuples (n+1+1) ω A, (A.encard : ℝ≥0∞) * ((p.1 (Fin.last (n+1))).encard : ℝ≥0∞) *
          (∏ i : Fin (n+1), mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * T p.1))
      rw [bracket_paths hC n T]
      simp only [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
      refine (row_contraction L b c ok g A B α F (hEnd n B)).trans_eq ?_
      simp only [T, sets, Fin.cons_last, last]
      ac_rfl
end Auxiliary150

set_option linter.unusedVariables false in
/-- The fixed-incidence version keeps both outer shapes and both incident sites before summation. In
the complete-path term J_C(v)/W(B,C) distributes the terminal contact over its incident sites. For
a first failed cluster the free future at v bounds the remaining connection. The two contracted
series use the actual ordered path measure. -/
theorem mixed_contact_path_series_domination_of_inputs
    (h_future_volume_exterior_formula :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
        (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
        (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let Δ := (βt : ℝ) - βs
      let θ := chiReal L βs / chiReal L βt
      let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
      let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
        ∂percolationMeasure L βt
      total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
      (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
      ∀ w : Site → ℂ,
        (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
        (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
        (∀ᵐ ω ∂percolationMeasure L βt,
          (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
            Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
        Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
        Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
          (percolationMeasure L βt) ∧
        (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
          (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
            ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt))
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) =>
          (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
        (∀ f : Set Site → ℝ≥0∞, Measurable f →
          (∀ A : Finset Site, A.Nonempty →
            Ppos βs βt 0 A = 0 ∧
            (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
            ∀ g : Set Site → ℝ≥0∞, Measurable g →
              Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
          (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
            Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
          volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
        (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
          Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
          (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
            ∫ q, f q.1 ∂rootedLaw L βt) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
          MemLp (fun q => f q.1) p (rootedLaw L βt) →
          (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
            Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
              (seedLaw βs βt)) ∧
          eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
            Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
        (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
          let X := fourierMark θ
          let J := fun b : ℝ =>
            (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
              Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
          (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
              (seedLaw βs b)) ∧
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
            ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
          (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
          ∀ A : Finset Site, A.Nonempty →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
              (seedLaw βs βt) ∧
            HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
              (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
            let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
          let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          eLpNorm e 2 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let D (A : Set Site) := finLift (attachRate L βs 1) A
    let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
      rootBracket L βs (fun ω A =>
        ∑' p : cycleTuples (n+1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
            (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
        ENNReal.ofReal (cycleUnitT L βs n)
    let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
      ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
    let sprinklingLaw := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let occurs (B : Shape) (ω : Bond → Bool) := ∃ x ∈ B.1, cluster ω x = (B.1 : Set Site)
    let hit (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B.1 ≤ 1 + Real.exp (-h) / 4
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ Relation.ReflTransGen edge B E
    let part (allGood : Bool) (A C : Shape) (u v : Site) :=
      let good := sprinklingLaw {p | hit A C u v p}
      if allGood then good else twoPointOff L β (A.1 ∪ C.1) u v - good
    let J (A : Shape) (u : Site) := ENNReal.ofReal (attachWeight L A.1 u)
    let db := (β : ℝ≥0∞) - (βs : ℝ≥0∞)
    let upper (allGood : Bool) (A C : Shape) (u v : Site) := ∑' n : ℕ, ∑' B : Fin (n + 1) → Shape,
      let last := B (Fin.last n)
      let H := Finset.univ.biUnion (fun i => (B i).1)
      let admissible (i : Fin (n + 1)) := D (B i).1 ≤ 1 + Real.exp (-h) / 4
      let pathWeight := db ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1
      let joint := percolationMeasure L βs {ω | occurs A ω ∧ ∀ i, occurs (B i) ω}
      let endpoint := percolationMeasure L β {ω | ∃ x ∈ C.1, clusterOff H ω x = (C.1 : Set Site)}
      let W := mergeRate L last.1 C.1
      if Function.Injective B ∧ Disjoint H (A.1 ∪ C.1) ∧ u ∈ (B 0).1 ∧
          (∀ i : Fin n, admissible i.castSucc) then
        J A u * pathWeight * joint * endpoint * J C v *
        (if allGood then
          if admissible (Fin.last n) ∧ v ∈ last.1 then
            ENNReal.ofReal (1 - Real.exp (-(db * W).toReal)) / (db * W) else 0
         else if ¬admissible (Fin.last n) then futureJoinProb L βs β last.1 v else 0)
      else 0
    let total (allGood : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
      (∑' z : Site, ∑' u : Site, ∑' v : Site, J A u * J (shift C z) v * part allGood A (shift C z) u v) /
      ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
    let ϑ := Real.exp (-h)
    let Gs := flowG L βs
    let y := chiReal L βs
    let Gbar := (1 - ϑ) / (db.toReal * y)
    let r := ENNReal.ofReal (db.toReal * Gs * y)
    let F := finLift fun A => (seedSpatialMoment L βs β 0 A).toReal
    let U (A : Set Site) := (F A - ϑ) / (1 - ϑ)
    (∀ (ok : Bool) (A C : Shape) (u v : Site),
      percolationMeasure L βs {ω | occurs A ω} * percolationMeasure L β {ω | occurs C ω} *
        J A u * J C v * part ok A C u v ≤ upper ok A C u v) ∧
    total true ≤ ENNReal.ofReal (Gs * Gbar * ϑ) * ∑' m : ℕ, r ^ m *
      mass (m+1) (fun p => if prefixOK p (m+1) then ENNReal.ofReal (U (p (Fin.last (m+1)))) else 0) ∧
    total false ≤ ENNReal.ofReal Gs * ∑' m : ℕ, r ^ m * mass (m+1) (fun p =>
      let last := p (Fin.last (m+1))
      if prefixOK p m ∧ 1 + ϑ / 4 < D last then ENNReal.ofReal (F last) else 0) := by
  classical
  refine ⟨1, ?_⟩
  intro L hL T hHistory βs β hst hβ hs₀ ht h d hwindow Site Shape shift anchor hanchor
    w D mass prefixOK sprinklingLaw occurs hit part J db upper total ϑ Gs y Gbar r F U
  let good (B : Auxiliary150.Shape) := D (B.1 : Set Auxiliary150.Site) ≤ 1 + Real.exp (-h) / 4
  have hOcc (B : Shape) : {ω | occurs B ω} = Auxiliary150.atom ∅ B := by
    ext ω
    exact Auxiliary150.atom_empty_iff.symm
  have hPart (ok : Bool) (A C : Shape) (u v : Site) :
      part ok A C u v = Auxiliary150.partProb L βs β ok good A C u v := by
    have hh : {q | hit A C u v q} = Auxiliary150.goodJoin (A.1 ∪ C.1) good u v := by
      ext q
      dsimp only [hit, Auxiliary150.goodJoin, Set.mem_ofPred_eq]
      simp_rw [← Auxiliary150.hit_iff_contact]
      rfl
    simp only [part, hh, Auxiliary150.partProb, sprinklingLaw]
  have hUpper (ok : Bool) (A C : Shape) (u v : Site) :
      upper ok A C u v = ∑' n, ∑' B : Fin (n + 1) → Shape, Auxiliary150.pathUpper L βs β ok good A C u v B := by
    refine tsum_congr fun n => tsum_congr fun B => ?_
    have hjoint : {ω | occurs A ω ∧ ∀ i, occurs (B i) ω} = Auxiliary150.atom ∅ A ∩ Auxiliary150.pathAtoms ∅ B := by
      ext ω
      simp only [Auxiliary150.pathAtoms, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, occurs, Auxiliary150.atom_empty_iff]
      rfl
    have hendpoint : {ω | ∃ x ∈ C.1, clusterOff (Finset.univ.biUnion (fun i => (B i).1)) ω x = (C.1 : Set Site)} =
        Auxiliary150.atom (Auxiliary150.pathUnion B) C := by ext ω; exact Auxiliary150.atom_iff.symm
    have hdb : db = ((β - βs : ℝ≥0) : ℝ≥0∞) := by simp [db, ENNReal.coe_sub]
    dsimp only [upper]
    simp only [hjoint, hendpoint, hdb, Auxiliary150.pathUpper, Auxiliary150.eligible, Auxiliary150.terminal]
    cases ok <;> simp only [Bool.false_eq_true, ite_true, ite_false, ite_and, mul_ite, mul_zero, Auxiliary150.pathUnion, Auxiliary150.J, Auxiliary150.last, good, J]
  constructor
  · intro ok A C u v
    rw [hOcc, hOcc, hPart, hUpper]
    exact Auxiliary150.fixed_incidence L hL hst hβ good ok A C u v
  have hbs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  let x := chiReal L β
  have hx : 0 < x := chiReal_pos (by simpa using hβ)
  have hy : 0 < y := chiReal_pos (by simpa using hbs)
  have mean_at (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) := (attachment_normalization_of_inputs.{0} (fun _ _ _ J hJ f _ hp => merger_generator_deriv J hJ f hp)
      (fun L b A z _ hE => cluster_conditioning_indep L b A z hE) hL hb).2.2.2.1
  have hG : 0 < Gs := Auxiliary45.flowG_pos_of_attachment_mean hbs (mean_at βs hbs)
  have hχ := (Auxiliary2967.chi_bijection_from_mean hL mean_at).1 (show 0 ≤ (βs : ℝ) ∧ ENNReal.ofReal βs < criticalIntensity L by simpa using hbs)
    (show 0 ≤ (β : ℝ) ∧ ENNReal.ofReal β < criticalIntensity L by simpa using hβ)
    (NNReal.coe_lt_coe.mpr hst)
  have hθ : ϑ = y / x := by
    change Real.exp (-h) = _
    rw [show -h = flowTime L βs - flowTime L β by dsimp only [h]; ring, Real.exp_sub, exp_flowTime (by simpa using hbs), exp_flowTime (by simpa using hβ)]
  have hθ₀ : 0 < ϑ := Real.exp_pos _
  have hθ₁ : ϑ < 1 := by rw [hθ]; exact (div_lt_one hx).mpr hχ
  have hdbe : db = ((β - βs : ℝ≥0) : ℝ≥0∞) := by simp [db, ENNReal.coe_sub]
  have hdb : 0 < db.toReal := by rw [hdbe, ENNReal.coe_toReal]; exact NNReal.coe_pos.mpr (tsub_pos_of_lt hst)
  have hde := ENNReal.ofReal_toReal (show db ≠ ⊤ by rw [hdbe]; exact ENNReal.coe_ne_top)
  have hXs : ENNReal.ofReal x = susceptibility L β := by rw [show x = chiReal L β from rfl, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hYs : ENNReal.ofReal y = susceptibility L βs := by rw [show y = chiReal L βs from rfl, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hbs).ne]
  let alpha (ok : Bool) : ℝ := if ok then (1-ϑ) / (ϑ * db.toReal) else x ^ 2 / y
  have hα (ok : Bool) : 0 ≤ alpha ok := by cases ok <;> simp [alpha] <;> positivity
  let mark (ok : Bool) (C : Set Site) := ENNReal.ofReal (if ok then U C else F C)
  obtain ⟨C₀, _, hT⟩ := h_future_volume_transport 0 (by norm_num)
  have hEnd (ok : Bool) (n) (B : Fin (n+1) → Shape) :
      Auxiliary150.endSum L βs β ok B ≤ ENNReal.ofReal (alpha ok) * (B (Fin.last n)).1.card * mark ok (B (Fin.last n)).1 := by
    let S := B (Fin.last n)
    have hn : (S.1.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast S.2.card_pos.ne'
    have hExt := h_future_volume_exterior_formula L hL βs β hst.le hβ S.1 S.2
    cases ok
    · have hMean := (hT L hL βs β hst.le hβ).1 S.1 S.2
      simp only [Pi.one_apply, mul_one] at hMean
      have hVolume := Auxiliary57.lintegral_later_mark_eq_tsum L βs β S.1 (fun _ => 1)
      simp only [ENNReal.tsum_set_const, mul_one, one_mul] at hVolume
      rw [hVolume] at hMean
      have hm : ENNReal.ofReal (F S.1) = seedSpatialMoment L βs β 0 S.1 := by
        change ENNReal.ofReal (finLift (fun A => (seedSpatialMoment L βs β 0 A).toReal) S.1) = _
        rw [finLift_coe, ENNReal.ofReal_toReal hExt.2.1.ne]
      let X := susceptibility L β
      let Y := susceptibility L βs
      let N : ℝ≥0∞ := S.1.card
      let V := ∑' v, futureJoinProb L βs β S.1 v
      have hy0 := (zero_lt_one.trans_le (one_le_susceptibility L βs)).ne'
      have hx0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      have hxn := ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne (ENNReal.natCast_ne_top S.1.card)
      have hαN : ENNReal.ofReal (alpha false) * N = X * (X * N / Y) := by
        dsimp only [alpha]
        rw [ite_eq_right Bool.false_ne_true, ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_pow hx.le, hXs, hYs]
        simp only [X, Y, N, pow_two, div_eq_mul_inv]
        ac_rfl
      calc
        _ = ∑' v : Site, (∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L β (Auxiliary150.atom (Auxiliary150.pathUnion B) C) * Auxiliary150.J L C v) * futureJoinProb L βs β S.1 v := by
            simp only [Auxiliary150.endSum, Auxiliary150.terminal, Bool.false_eq_true, false_implies, ite_false, ite_true]
            simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
            rw [tsum_comm]
            simp only [ENNReal.tsum_mul_right]
            rfl
        _ ≤ X * V := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum fun v => mul_le_mul' (Auxiliary150.endpoint_weight_le L hL hβ _ v) le_rfl
        _ = _ := by
          change X * V = (ENNReal.ofReal (alpha false) * N) * ENNReal.ofReal (F S.1)
          rw [hαN, hm, ← hMean, mul_assoc, ← mul_assoc (X * N / Y), ENNReal.div_mul_div_cancel hy0 (susceptibility_lt_top hbs).ne,
            ENNReal.div_self (mul_ne_zero hx0 hn) hxn, one_mul]
    · simp only [Auxiliary150.endSum, true_implies]
      refine (Auxiliary150.terminal_good_sum (b := βs) L hβ B).trans_eq ?_
      let ext := ∫⁻ ω, ∑' C : clustersOff S.1 ω, ((C : Set Site).encard : ℝ≥0∞) * Auxiliary150.hitMass L βs β S C ∂percolationMeasure L β
      have hExt' : ext < ⊤ ∧ (seedSpatialMoment L βs β 0 S.1).toReal = ϑ + ϑ / S.1.card * ext.toReal := by
        rw [hθ]
        simpa only [ext, Auxiliary150.hitMass, NNReal.coe_sub hst.le] using And.intro hExt.1 hExt.2.2.1
      have hcard : 0 < (S.1.card : ℝ) := by exact_mod_cast S.2.card_pos
      have hEq : ext.toReal / db.toReal = alpha true * S.1.card * U S.1 := by
        change ext.toReal / db.toReal = alpha true * S.1.card * ((finLift (fun A => (seedSpatialMoment L βs β 0 A).toReal) (S.1 : Set Site) - ϑ) / (1 - ϑ))
        rw [finLift_coe _ S.1, hExt'.2, add_sub_cancel_left]
        simp only [alpha, ite_true]
        field_simp [hθ₀.ne', (sub_pos.mpr hθ₁).ne', hdb.ne', hcard.ne']
      change ext / ((β-βs : ℝ≥0) : ℝ≥0∞) = _
      rw [← hdbe, ← ENNReal.ofReal_toReal hExt'.1.ne, ← hde, ← ENNReal.ofReal_div_of_pos hdb,
        hEq, ENNReal.ofReal_mul (mul_nonneg (hα true) hcard.le), ENNReal.ofReal_mul (hα true), ENNReal.ofReal_natCast]
      rfl
  let g (C : Set Site) := D C ≤ 1 + ϑ / 4
  have hg (A : Shape) (z : Site) : good (shift A z) ↔ good A := by
    have he : (shift A z).1 = A.1.image (· + z) := by ext v; simp [shift]
    simp only [good, D, finLift_coe, he]
    rw [Auxiliary150.attach_one_shift L βs A.1 z]
  have htotal (ok : Bool) : total ok = (susceptibility L βs * susceptibility L β ^ 2)⁻¹ * ∑' A : Auxiliary150.RootShape, ∑' C : Shape, (C.1.card : ℝ≥0∞) *
          percolationMeasure L βs (Auxiliary150.atom ∅ (Auxiliary150.rootShape A)) * percolationMeasure L β (Auxiliary150.atom ∅ C) * (∑' u : Site, ∑' v : Site,
            J (Auxiliary150.rootShape A) u * J C v * Auxiliary150.partProb L βs β ok good (Auxiliary150.rootShape A) C u v) := by
    simp only [total, hPart]
    refine Auxiliary150.outer_reroot hbs hβ shift (fun _ _ => rfl) anchor (fun A C => ∑' u : Site, ∑' v : Site, J A u * J C v * Auxiliary150.partProb L βs β ok good A C u v) ?_
    intro A C z
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun v => ?_
    change J (shift A z) (u+z) * J (shift C z) (v+z) * Auxiliary150.partProb L βs β ok good (shift A z) (shift C z) (u+z) (v+z) = _
    rw [Auxiliary150.part_shift shift (fun _ _ => rfl) L βs β ok good hg]
    simp only [J, shift, attachWeight, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight, add_sub_add_right_eq_sub]
    rfl
  have hpre (n : ℕ) (p : Fin (n+1+1) → Set Site) (ok : Bool) :
      Auxiliary150.pathTest ok g p ↔ if ok then prefixOK p (n+1)
        else prefixOK p n ∧ 1 + ϑ / 4 < D (p (Fin.last (n+1))) := by
    have hm : (∀ i : Fin n, g (p i.castSucc.succ)) ↔ prefixOK p n := by
      constructor
      · intro H i hi hj
        let j : Fin n := ⟨i.val - 1, by omega⟩
        have he : j.castSucc.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        exact he ▸ H j
      · exact fun H i => H i.castSucc.succ (by change 0 < i.val + 1; omega) (by change i.val + 1 ≤ n; omega)
    rw [Auxiliary150.pathTest, hm]
    cases ok
    · simp [g, not_le]
    · simp only [ite_true]
      exact ⟨fun ⟨H, Hlast⟩ i hi _ => if hn : i.val ≤ n then H i hi hn else (show i = Fin.last (n+1) from Fin.ext (by change i.val = n+1; omega)).symm ▸ Hlast,
        fun H => ⟨fun i hi _ => H i hi (Nat.lt_succ_iff.mp i.isLt), H _ (by simp) (by simp)⟩⟩
  have hscalar (ok : Bool) (n : ℕ) : (susceptibility L βs * susceptibility L β ^ 2)⁻¹ * ENNReal.ofReal (alpha ok) * db^n =
        ENNReal.ofReal (if ok then Gs * Gbar * ϑ else Gs) * r^n /
          ENNReal.ofReal (cycleUnitT L βs (n+1)) := by
    have hp := mul_pos hy (pow_pos (mul_pos hG hy) (n+1))
    rw [← hYs, ← hXs, ← ENNReal.ofReal_pow hx.le, ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hy (pow_pos hx 2)), ← hde, ← ENNReal.ofReal_pow hdb.le]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hy (pow_pos hx 2)).le), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (mul_pos hy (pow_pos hx 2)).le) (hα ok))]
    rw [show r = ENNReal.ofReal (db.toReal * Gs * y) from rfl, ← ENNReal.ofReal_pow (by positivity)]
    have hn : cycleUnitT L βs (n+1) = y * (Gs*y)^(n+1) := rfl
    rw [hn, ← ENNReal.ofReal_mul (show 0 ≤ (if ok then Gs * Gbar * ϑ else Gs) by
      cases ok <;> simp only [ite_true, Bool.false_eq_true, ite_false, Gbar] <;> positivity), ← ENNReal.ofReal_div_of_pos hp]
    congr 1
    cases ok <;> simp only [alpha, ite_true, Bool.false_eq_true, ite_false, Gbar, hθ, mul_pow, pow_succ]
    all_goals field_simp [hx.ne', hy.ne', hG.ne', hdb.ne', pow_ne_zero _ hG.ne', pow_ne_zero _ hy.ne']
  have hbound (ok : Bool) := Auxiliary150.contract_series hL hst hβ ok g (ENNReal.ofReal (alpha ok)) (mark ok) (hEnd ok)
  constructor
  all_goals
    rw [htotal]
    refine (mul_le_mul' le_rfl (hbound _)).trans_eq ?_
    simp only [← mul_assoc, ← ENNReal.tsum_mul_left, ← hdbe]
    refine tsum_congr fun n => ?_
    rw [hscalar]
    simp only [mass, hpre, mark, Bool.false_eq_true, ite_true, ite_false, div_eq_mul_inv]
    ac_rfl
end Z6
