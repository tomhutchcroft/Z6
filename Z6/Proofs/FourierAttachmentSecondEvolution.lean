module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.AttachmentNormalization
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Evolution.GeneratorAux
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierAttachmentSecondEvolutionAux
import Z6.Proofs.FourierAttachmentSecondEvolutionAux2
import Z6.Proofs.FourierAttachmentSecondEvolutionAux3
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Second evolution of the Fourier attachment -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1217 PercLib.Probability PercLib.Probability.FiniteProfile

private theorem loss_fourier_summable_and_mass {L : ℕ} {β : ℝ≥0}
    (hP : lossP L β < ⊤) (hPm : ∑' z, lossPDisp L β z = lossP L β)
    (hQ0 : ∀ z, 0 ≤ lossQDisp L β z) (hQs : Summable (lossQDisp L β))
    (hQm : ∑' z, lossQDisp L β z = lossQ L β) :
    (∀ θ, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ)) ∧
    (∀ θ, |(∑' z, (lossRDisp L β z : ℂ) • mFourier z θ).re| ≤
      (lossP L β).toReal + 2 * lossQ L β) ∧
    (∑' z, (lossRDisp L β z : ℂ) • mFourier z 0).re =
      (lossP L β).toReal + 2 * lossQ L β := by
  have hPs : Summable (fun z => (lossPDisp L β z).toReal) :=
    ENNReal.summable_toReal (hPm ▸ hP.ne)
  have hRs : Summable (lossRDisp L β) := hPs.add (hQs.mul_left 2)
  have hR0 (z : Site) : 0 ≤ lossRDisp L β z :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (hQ0 z))
  have hRmass : ∑' z, lossRDisp L β z = (lossP L β).toReal + 2 * lossQ L β := by
    unfold lossRDisp
    rw [hPs.tsum_add (hQs.mul_left 2), tsum_mul_left, hQm,
      ← ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top (hPm ▸ hP.ne) (le_tsum _ z)), hPm]
  have hnorm (θ : UnitAddTorus (Fin 6)) (z : Site) :
      ‖(lossRDisp L β z : ℂ) • mFourier z θ‖ ≤ lossRDisp L β z := by
    rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR0 z)]
    exact mul_le_of_le_one_right (hR0 z) (Auxiliary23.norm_mFourier_apply_le θ z)
  refine ⟨fun θ => Summable.of_norm_bounded hRs (hnorm θ), fun θ => ?_, ?_⟩
  · exact (Complex.abs_re_le_norm _).trans (hRmass ▸ tsum_of_norm_bounded hRs.hasSum (hnorm θ))
  · rw [← hRmass, Complex.re_tsum (Summable.of_norm_bounded hRs (hnorm 0))]
    simp [mFourier, fourier_apply]

private theorem contact_square_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    volumeBiased L β (fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  have hG : 0 ≤ flowG L β := Auxiliary214.flowG_nonneg' hβ
  have hbound (A : Set Site) :
      (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2 ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hG), ← eNorm_eq_nnNorm, ← ofReal_norm]
    gcongr
    exact Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A
  unfold volumeBiased
  calc
    _ ≤ (∫⁻ ω, (cluster ω 0).encard * ENNReal.ofReal ((flowG L β)⁻¹ ^ 2)
        ∂percolationMeasure L β) / susceptibility L β := by
      gcongr with ω
      exact hbound (cluster ω 0)
    _ < ⊤ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      change (susceptibility L β * _) / _ < _
      exact ENNReal.div_lt_top (ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne ENNReal.ofReal_ne_top)
        (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β)))

private noncomputable def squareDisp (L : ℕ) (β : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∑' A : Finset Site, Auxiliary105.bracketAtom L β A *
    ∑' u, attachMeasure L β A u * attachMeasure L β A (u+z)

private theorem squareDisp_eq_fiber (L : ℕ) (β : ℝ≥0) (z : Site) :
    squareDisp L β z = ∑' p : {p : Auxiliary105.Sample // Auxiliary105.displacement p = z},
      Auxiliary105.displacementWeight L β p := by
  let e : (Finset Site × Site) ≃ {p : Auxiliary105.Sample // Auxiliary105.displacement p = z} := {
    toFun := fun p => ⟨(p.1,p.2+z,p.2), add_sub_cancel_left p.2 z⟩
    invFun := fun p => (p.1.1,p.1.2.2)
    left_inv := fun _ => rfl
    right_inv := fun p => Subtype.ext (Prod.ext rfl (Prod.ext (by
      have h := p.2
      change p.1.2.1 - p.1.2.2 = z at h
      change p.1.2.2 + z = p.1.2.1
      calc _ = p.1.2.2 + (p.1.2.1 - p.1.2.2) := congrArg (p.1.2.2 + ·) h.symm
           _ = _ := add_sub_cancel p.1.2.2 p.1.2.1) rfl)) }
  rw [← e.tsum_eq]
  unfold squareDisp
  rw [tsum_prod']
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => tsum_congr fun u => ?_
  change _ = Auxiliary105.bracketAtom L β A * (attachMeasure L β A (u+z) * attachMeasure L β A u)
  rw [mul_comm (attachMeasure L β A u)]

private theorem squareDisp_mass {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, squareDisp L β z) < ⊤ := by
  simp_rw [squareDisp_eq_fiber]
  exact (tsum_fiberwise _ _).trans_lt (Auxiliary105.square_mass_lt_top hL hβ)

private noncomputable def distinctMass (L : ℕ) (β : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' y, distinctPathTransport L z ω 0 y ∂percolationMeasure L β

private theorem squareDisp_decomp {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    distinctMass L β z + ENNReal.ofReal (lossQDisp L β z) = squareDisp L β z := by
  let q (A : Finset Site) := ∑' x : {x : Site // x ∉ A}, ∑' y : {y : Site // y ∉ A},
    attachWeight L A x * attachWeight L A y * ∑' u, vertexDeficit L β A x u y (u+z)
  have hq (A : Finset Site) : 0 ≤ q A := tsum_nonneg fun x => tsum_nonneg fun y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      (tsum_nonneg fun _ => Auxiliary47.vertexDeficit_nonneg L β A _ _ _ _)
  have hA (A : Finset Site) : (∫⁻ ω, ∑' u, exteriorDistinctPair L A u (u+z) (closeAt A ω)
      ∂percolationMeasure L β) + ENNReal.ofReal (q A) =
        ∑' u, attachMeasure L β A u * attachMeasure L β A (u+z) :=
    exteriorDistinctPair_add_deficit hβ A z
  let G (K : Set Site) := ENNReal.ofReal (finLift q K) / (K.encard : ℝ≥0∞)
  have hsum : (∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β) =
      ∑' A, Auxiliary105.bracketAtom L β A * ENNReal.ofReal (q A) := by
    rw [lintegral_comp_cluster_eq_tsum hβ]
    refine tsum_congr fun A => ?_
    simp only [G, finLift_coe, Auxiliary105.bracketAtom, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      div_eq_mul_inv]
    ac_rfl
  have hfin : (∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
    rw [hsum]
    refine lt_of_le_of_lt (tsum_le_tsum (fun A => mul_le_mul_right ?_ _))
      ((le_tsum (squareDisp L β) z).trans_lt (squareDisp_mass hL hβ))
    exact ((le_add_left le_rfl).trans_eq (hA A))
  have hterm : ENNReal.ofReal (lossQDisp L β z) =
      ∑' A, Auxiliary105.bracketAtom L β A * ENNReal.ofReal (q A) := by
    rw [← hsum]
    have hm := aemeasurable_comp_cluster' hβ G
    have hf : ∀ᵐ ω ∂percolationMeasure L β, G (cluster ω 0) < ⊤ := by
      filter_upwards [] with ω
      refine ENNReal.div_lt_top ENNReal.ofReal_ne_top ?_
      have hcard : (1 : ℕ∞) ≤ (cluster ω 0).encard :=
        Set.one_le_encard_iff_nonempty.2 ⟨0, mem_cluster_self ω 0⟩
      exact (zero_lt_one.trans_le (by exact_mod_cast hcard)).ne'
    have he : lossQDisp L β z = ∫ ω, (G (cluster ω 0)).toReal ∂percolationMeasure L β := by
      unfold lossQDisp clusterAverageReal
      apply integral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      have hK : (cluster ω 0).Finite := hω 0
      simp only [G, ENNReal.toReal_div, finLift, dite_eq_left hK, ENNReal.toReal_ofReal (hq _)]
      congr 2
      simp_rw [Auxiliary47.displacement_term_eq_vertexDeficit]
    rw [he, integral_toReal hm hf, ENNReal.ofReal_toReal hfin.ne]
  rw [distinctMass, distinctPath_reroot L β z, distinctPath_incoming_conditional hβ, hterm]
  unfold squareDisp
  rw [← tsum_add]
  refine tsum_congr fun A => ?_
  rw [← hA A, Auxiliary105.bracketAtom, mul_add]
  congr 1
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem squareDisp_fourier {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (volumeBiased L β fun K => (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal =
      (∑' z, (squareDisp L β z).toReal * (mFourier z θ).re) /
        (flowG L β ^ 2 * chiReal L β ^ 3) := by
  let f (p : Auxiliary105.Sample) := (Auxiliary105.displacementWeight L β p).toReal * (mFourier (Auxiliary105.displacement p) θ).re
  have hf : Summable fun p => ‖f p‖ := by
    refine (ENNReal.summable_toReal (Auxiliary105.square_mass_lt_top hL hβ).ne).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    rw [show f p = _ from rfl, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.abs_re_mFourier_le θ _)
  rw [Auxiliary105.square_transform hL hβ (Auxiliary243.flowG_pos hL hβ),
    Complex.re_tsum (Summable.of_norm_bounded
      (ENNReal.summable_toReal (Auxiliary105.square_mass_lt_top hL hβ).ne) (fun p => by
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)))]
  congr 1
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (∑' p, f p) = _
  rw [← (hf.of_norm.hasSum.tsum_fiberwise Auxiliary105.displacement).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [squareDisp_eq_fiber]
  let U := {p : Auxiliary105.Sample // Auxiliary105.displacement p = z}
  have hf' (p : U) : Auxiliary105.displacementWeight L β p ≠ ⊤ :=
    ne_top_of_le_ne_top (Auxiliary105.square_mass_lt_top hL hβ).ne (le_tsum _ p.1)
  change (∑' p : U, f p) = _
  rw [ENNReal.tsum_toReal_eq hf', ← tsum_mul_right]
  exact tsum_congr fun p => by simp only [f, p.2]

private theorem clusterLabels_measurable (x y : Site) :
    MeasurableSet {ω : Bond → Bool | cluster ω x = cluster ω y} := by
  convert Bridge.measurable_cluster x (measurableSet_mem y) using 1
  exact Set.ext fun ω => root_label_eq ω x y

private theorem measurable_chainEdges (L : ℕ) (z : Site) (e f : Edge) :
    Measurable fun ω => chainEdges L ω z e f := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      simp only [chainEdges, middle_count]
      apply Measurable.ite (clusterLabels_measurable 0 z) measurable_const
      apply measurable_const.mul
      apply Measurable.ite _ measurable_const measurable_const
      let e := clusterLabels_measurable
      exact (e a 0 |>.inter ((e b c).inter ((e d z).inter ((e b 0).compl.inter (e b z).compl)))).union
        (((e a 0).inter ((e b d).inter ((e c z).inter ((e b 0).compl.inter (e b z).compl)))).union
          (((e b 0).inter ((e a c).inter ((e d z).inter ((e a 0).compl.inter (e a z).compl)))).union
           ((e b 0).inter ((e a d).inter ((e c z).inter ((e a 0).compl.inter (e a z).compl))))))

private theorem measurable_repeatEdges (L : ℕ) (z : Site) (e f : Edge) :
    Measurable fun ω => repeatEdges L ω z e f := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      simp only [repeatEdges, edgeBetween_label]
      apply Measurable.ite _ measurable_const measurable_const
      let e := clusterLabels_measurable
      exact (e 0 z).compl.inter
        ((((e 0 a).inter (e z b)).union ((e 0 b).inter (e z a))).inter
          (((e 0 c).inter (e z d)).union ((e 0 d).inter (e z c))))

private abbrev DiagramIndex := Site × Edge × Edge

private def openingIndex : DiagramIndex ≃ MarkIndex 2 :=
  (Equiv.refl Site).prodCongr (finTwoArrowEquiv Edge).symm

private theorem opening_diagram (L : ℕ) (p : DiagramIndex) (v : Set Edge) :
    let δ := doubleOpening L (openingIndex p) v
    let ω := Bridge.toBondConfig v
    let c := chainEdges L ω p.1 p.2.1 p.2.2
    let d := chainEdges L ω p.1 p.2.2 p.2.1
    let r := repeatEdges L ω p.1 p.2.1 p.2.2
    δ = c.toReal + d.toReal - r.toReal ∧
      c + d + r = ENNReal.ofReal ‖δ‖ := by
  classical
  rcases p with ⟨z,e,f⟩
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      dsimp only
      change doubleOpening L (z, ![s(a,b),s(c,d)]) v = _ ∧ _ = ENNReal.ofReal
        ‖doubleOpening L (z, ![s(a,b),s(c,d)]) v‖
      rw [second_opening_pair]
      simp only [← Bridge.cluster_toBondConfig]
      let ω := Bridge.toBondConfig v
      let K := cluster ω 0
      let Z := cluster ω z
      let A := cluster ω a
      let B := cluster ω b
      let C := cluster ω c
      let D := cluster ω d
      let w := interaction L (b-a) * interaction L (d-c)
      have hw : 0 ≤ w := mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
      have hw' : (Bridge.boxKernel L s(a,b) : ℝ≥0∞) * (Bridge.boxKernel L s(c,d) : ℝ≥0∞) =
          ENNReal.ofReal w := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Bridge.coe_boxKernel_mk, Bridge.coe_boxKernel_mk]
      simp only [chainEdges, repeatEdges, middle_count, edgeBetween_label, hw', mul_comm
        (Bridge.boxKernel L s(c,d) : ℝ≥0∞)]
      let fwd : Prop := ((A = K ∧ B = C ∧ D = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (A = K ∧ B = D ∧ C = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (B = K ∧ A = C ∧ D = Z ∧ A ≠ K ∧ A ≠ Z) ∨ (B = K ∧ A = D ∧ C = Z ∧ A ≠ K ∧ A ≠ Z))
      let bwd : Prop := ((C = K ∧ D = A ∧ B = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (C = K ∧ D = B ∧ A = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (D = K ∧ C = A ∧ B = Z ∧ C ≠ K ∧ C ≠ Z) ∨ (D = K ∧ C = B ∧ A = Z ∧ C ≠ K ∧ C ≠ Z))
      let rep : Prop := ((K = A ∧ Z = B) ∨ (K = B ∧ Z = A)) ∧ ((K = C ∧ Z = D) ∨ (K = D ∧ Z = C))
      let a₀ : ℝ≥0∞ := if K = Z then 0 else ENNReal.ofReal w * (if fwd then 1 else 0)
      let b₀ : ℝ≥0∞ := if K = Z then 0 else ENNReal.ofReal w * (if bwd then 1 else 0)
      let c₀ : ℝ≥0∞ := if K ≠ Z ∧ rep then ENNReal.ofReal w else 0
      let d₀ : ℝ := w * (if K = Z then 0 else
        ((if fwd then 1 else 0) + (if bwd then 1 else 0) - (if rep then 1 else 0)))
      change w * (if K = Z then 0 else ((if fwd then 1 else 0) +
        (if bwd then 1 else 0) - (if rep then 1 else 0))) =
        a₀.toReal + b₀.toReal - c₀.toReal ∧ a₀ + b₀ + c₀ = ENNReal.ofReal ‖d₀‖
      by_cases h : K = Z
      · simp [a₀, b₀, c₀, d₀, h]
      · have h₁ (hc : ((A = K ∧ B = C ∧ D = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (A = K ∧ B = D ∧ C = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (B = K ∧ A = C ∧ D = Z ∧ A ≠ K ∧ A ≠ Z) ∨ (B = K ∧ A = D ∧ C = Z ∧ A ≠ K ∧ A ≠ Z))) :
            ¬ ((C = K ∧ D = A ∧ B = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (C = K ∧ D = B ∧ A = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (D = K ∧ C = A ∧ B = Z ∧ C ≠ K ∧ C ≠ Z) ∨ (D = K ∧ C = B ∧ A = Z ∧ C ≠ K ∧ C ≠ Z)) ∧ ¬ (((K = A ∧ Z = B) ∨ (K = B ∧ Z = A)) ∧ ((K = C ∧ Z = D) ∨ (K = D ∧ Z = C))) := by
          grind
        have h₂ (hc : ((C = K ∧ D = A ∧ B = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (C = K ∧ D = B ∧ A = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (D = K ∧ C = A ∧ B = Z ∧ C ≠ K ∧ C ≠ Z) ∨ (D = K ∧ C = B ∧ A = Z ∧ C ≠ K ∧ C ≠ Z))) :
            ¬ (((K = A ∧ Z = B) ∨ (K = B ∧ Z = A)) ∧ ((K = C ∧ Z = D) ∨ (K = D ∧ Z = C))) := by
          grind
        by_cases hc : fwd
        · obtain ⟨hd,hr⟩ := h₁ hc
          simp [a₀, b₀, c₀, d₀, fwd, bwd, rep, h, hc, hd, hr, hw, abs_of_nonneg]
        · by_cases hd : bwd
          · simp [a₀, b₀, c₀, d₀, fwd, bwd, rep, h, hc, hd, h₂ hd, hw, abs_of_nonneg]
          · by_cases hr : rep <;>
              simp [a₀, b₀, c₀, d₀, fwd, bwd, rep, h, hc, hd, hr, hw, abs_of_nonneg]

private theorem opening_enorm_summable {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hM : MomentBounds L) :
    (∑' p : MarkIndex 2, ∫⁻ v, ‖doubleOpening L p v‖ₑ ∂prodBernoulli (profile L β)) < ⊤ := by
  classical
  obtain ⟨c,hbc,hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hb : β < c := ENNReal.coe_lt_coe.mp hbc
  let q := ENNReal.ofReal (1 - Real.exp (-(c : ℝ) * entryJ L))
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (NNReal.coe_pos.mpr ((zero_le : (0 : ℝ≥0) ≤ β).trans_lt hb)))
      (entryJ_pos hL))))).ne'
  let K := ENNReal.ofReal (4 * entryJ L ^ 2)
  have h (p : MarkIndex 2) :
      (∫⁻ v, ‖doubleOpening L p v‖ₑ ∂prodBernoulli (profile L β)) ≤
        K * (q ^ 2)⁻¹ * prodBernoulli (profile L c) (allConnected (exploredSites p)) := by
    by_cases h0 : ∃ e ∈ markEdges p, Bridge.boxKernel L e = 0
    · obtain ⟨e, he, hz⟩ := h0
      rw [markEdges_two, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [doubleOpening, hz]
    let E := (· ∪ (markEdges p : Set Edge)) ⁻¹' allConnected (exploredSites p)
    have hE : MeasurableSet E := (allConnected_measurable _).preimage
      (measurable_id.union measurable_const)
    have he : prodBernoulli (profile L β) E ≤
        (q ^ 2)⁻¹ * prodBernoulli (profile L c) (allConnected (exploredSites p)) := by
      simpa only [E, q, inter_univ] using forced_probability_le hL hb.le
        ((zero_le : (0 : ℝ≥0) ≤ β).trans_lt hb) (markEdges p) (Finset.card_image_le.trans (by simp))
        (fun e he hz => h0 ⟨e,he,hz⟩) Set.univ (allConnected_measurable _) (allConnected_isUpperSet _)
    calc
      _ ≤ ∫⁻ v, E.indicator (fun _ => K) v ∂prodBernoulli (profile L β) := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ E
        · rw [indicator_of_mem hv, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (doubleOpening_bound hL p v)
        · rw [indicator_of_notMem hv, doubleOpening_zero_off p v (by simpa only [E, mem_preimage, markEdges_two] using hv), eNorm_zero]
      _ ≤ _ := by
        rw [lintegral_indicator_const hE, mul_assoc]
        exact mul_le_mul_right he _
  refine (tsum_le_tsum h).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero _ hq))))
    (tsum_explored_probability hc (hM c hc 5))

private theorem diagramSeries {μ : Measure (Bond → Bool)}
    {F : DiagramIndex → (Bond → Bool) → ℝ≥0∞}
    (hm : ∀ p, Measurable (F p)) (hF : (∑' p, ∫⁻ ω, F p ω ∂μ) < ⊤)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) :
    Summable (fun p => g p.1 * (∫⁻ ω, F p ω ∂μ).toReal) ∧
      (∑' p, g p.1 * (∫⁻ ω, F p ω ∂μ).toReal) =
        ∑' z, g z * (∫⁻ ω, ∑' ef : Edge × Edge, F (z,ef) ω ∂μ).toReal := by
  have hs : Summable (fun p => g p.1 * (∫⁻ ω, F p ω ∂μ).toReal) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hF.ne) fun p => by
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hg p.1)
  refine ⟨hs, hs.tsum_prod.trans ?_⟩
  refine tsum_congr fun z => ?_
  rw [lintegral_tsum (fun ef => (hm (z,ef)).aemeasurable), ENNReal.tsum_toReal_eq fun ef =>
    ne_top_of_le_ne_top hF.ne (le_tsum _ (z,ef))]
  change (∑' ef : Edge × Edge, g z * (∫⁻ ω, F (z,ef) ω ∂μ).toReal) = _
  exact tsum_mul_left

private theorem latticeValue_second_diagrams {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hM : MomentBounds L)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) :
    (∑' z, lossPDisp L β z) < ⊤ ∧
    latticeValue L g 2 β =
      2 * (∑' z, g z * (distinctMass L β z).toReal) -
        (∑' z, g z * (lossPDisp L β z).toReal) := by
  classical
  let ν := prodBernoulli (profile L β)
  let μ := percolationMeasure L β
  let C (p : DiagramIndex) (ω : Bond → Bool) := chainEdges L ω p.1 p.2.1 p.2.2
  let P (p : DiagramIndex) (ω : Bond → Bool) := repeatEdges L ω p.1 p.2.1 p.2.2
  let sw : DiagramIndex ≃ DiagramIndex := (Equiv.refl Site).prodCongr (Equiv.prodComm Edge Edge)
  let δ (p : DiagramIndex) := doubleOpening L (openingIndex p)
  have hmap : Measure.map Bridge.toBondConfig ν = μ := by
    simpa only [μ, ν, profile, Real.toNNReal_coe, PercLib.Percolation.Bond.law] using
      (Bridge.percolationMeasure_eq_map L β).symm
  have hC (p : DiagramIndex) : Measurable (C p) := measurable_chainEdges L _ _ _
  have hP (p : DiagramIndex) : Measurable (P p) := measurable_repeatEdges L _ _ _
  have hΔ : (∑' p, ∫⁻ v, ‖δ p v‖ₑ ∂ν) < ⊤ :=
    (openingIndex.tsum_eq (fun p => ∫⁻ v, ‖doubleOpening L p v‖ₑ ∂ν)).trans_lt
      (opening_enorm_summable hL hβ hM)
  have hbound (p : DiagramIndex) : (∫⁻ ω, C p ω ∂μ) + (∫⁻ ω, C (sw p) ω ∂μ) +
      (∫⁻ ω, P p ω ∂μ) = ∫⁻ v, ‖δ p v‖ₑ ∂ν := by
    let F (ω : Bond → Bool) := C p ω + C (sw p) ω
    have hF : Measurable F := (hC p).add (hC (sw p))
    let G (ω : Bond → Bool) := F ω + P p ω
    have hG : Measurable G := hF.add (hP p)
    rw [← lintegral_add_left (hC p)]
    change (∫⁻ ω, F ω ∂μ) + (∫⁻ ω, P p ω ∂μ) = _
    rw [← lintegral_add_left hF]
    change (∫⁻ ω, G ω ∂μ) = _
    rw [← hmap, lintegral_map hG Bridge.measurable_toBondConfig]
    exact lintegral_congr fun v => by rw [← ofReal_norm]; exact (opening_diagram L p v).2
  have hCb (p : DiagramIndex) : (∫⁻ ω, C p ω ∂μ) ≤ ∫⁻ v, ‖δ p v‖ₑ ∂ν :=
    (le_add_right le_rfl).trans ((le_add_right le_rfl).trans_eq (hbound p))
  have hPb (p : DiagramIndex) : (∫⁻ ω, P p ω ∂μ) ≤ ∫⁻ v, ‖δ p v‖ₑ ∂ν :=
    (le_add_left le_rfl).trans_eq (hbound p)
  have hCf := (tsum_le_tsum hCb).trans_lt hΔ
  have hPf := (tsum_le_tsum hPb).trans_lt hΔ
  have hCsf : (∑' p, ∫⁻ ω, C (sw p) ω ∂μ) < ⊤ := (sw.tsum_eq _).trans_lt hCf
  have hPt (z : Site) :
      (∫⁻ ω, ∑' ef : Edge × Edge, P (z,ef) ω ∂μ) = lossPDisp L β z := by
    rw [lossPDisp_rooted hβ]
    exact lintegral_congr fun ω => by rw [tsum_prod']; exact sum_repeatEdges L ω z
  have hCt (z : Site) :
      (∫⁻ ω, ∑' ef : Edge × Edge, C (z,ef) ω ∂μ) = distinctMass L β z := by
    rw [distinctMass, distinctPath_outgoing hβ]
    exact lintegral_congr fun ω => by rw [tsum_prod']; exact sum_chainEdges L ω z
  refine ⟨?_ , ?_⟩
  · rw [← funext hPt, show (fun z => ∫⁻ ω, ∑' ef : Edge × Edge, P (z,ef) ω ∂μ) =
      fun z => ∑' ef : Edge × Edge, ∫⁻ ω, P (z,ef) ω ∂μ from
         funext fun z => lintegral_tsum (fun ef => (hP (z,ef)).aemeasurable)]
    exact (tsum_prod' (f := fun p => ∫⁻ ω, P p ω ∂μ)).symm.trans_lt hPf
  unfold latticeValue
  rw [← openingIndex.tsum_eq]
  have hsplit (p : DiagramIndex) : (∫ v, δ p v ∂ν) =
      (∫⁻ ω, C p ω ∂μ).toReal + (∫⁻ ω, C (sw p) ω ∂μ).toReal -
        (∫⁻ ω, P p ω ∂μ).toReal := by
    have hI {F : (Bond → Bool) → ℝ≥0∞} (hm : Measurable F)
        (hfin : (∫⁻ ω, F ω ∂μ) < ⊤) :
        Integrable (fun v => (F (Bridge.toBondConfig v)).toReal) ν ∧
          (∫ v, (F (Bridge.toBondConfig v)).toReal ∂ν) = (∫⁻ ω, F ω ∂μ).toReal := by
      have hf := hm.comp Bridge.measurable_toBondConfig
      have he : (∫⁻ v, F (Bridge.toBondConfig v) ∂ν) = ∫⁻ ω, F ω ∂μ :=
        by rw [← lintegral_map hm Bridge.measurable_toBondConfig, hmap]
      have ht := he.trans_lt hfin
      exact ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable ht.ne,
        (integral_toReal hf.aemeasurable (ae_lt_top hf ht.ne)).trans (congrArg ENNReal.toReal he)⟩
    obtain ⟨hc,hc'⟩ := hI (hC p) ((le_tsum _ p).trans_lt hCf)
    obtain ⟨hd,hd'⟩ := hI (hC (sw p)) ((le_tsum _ p).trans_lt hCsf)
    obtain ⟨hp,hp'⟩ := hI (hP p) ((le_tsum _ p).trans_lt hPf)
    rw [← hc', ← hd', ← hp', ← integral_add hc hd]
    rw [← integral_sub (show Integrable (fun v =>
      (C p (Bridge.toBondConfig v)).toReal + (C (sw p) (Bridge.toBondConfig v)).toReal) ν
      from hc.add hd) hp]
    exact integral_congr_ae (ae_of_all _ (fun v => (opening_diagram L p v).1))
  have hs₁ := diagramSeries hC hCf hg
  have hs₂ := diagramSeries (fun p => hC (sw p)) hCsf hg
  have hs₃ := diagramSeries hP hPf hg
  have hterm (p : DiagramIndex) :
      g (openingIndex p).1 * (∫ v, openingCoefficient L (openingIndex p).1 2 (openingIndex p).2 v ∂ν) =
      (g p.1 * (∫⁻ ω, C p ω ∂μ).toReal + g p.1 * (∫⁻ ω, C (sw p) ω ∂μ).toReal) -
        g p.1 * (∫⁻ ω, P p ω ∂μ).toReal := by
    rw [show (fun v => openingCoefficient L (openingIndex p).1 2 (openingIndex p).2 v) =
      δ p from funext (openingCoefficient_two L (openingIndex p)), hsplit p]
    change g p.1 * (_ + _ - _) = _
    ring
  have hswap : (∑' p, g p.1 * (∫⁻ ω, C (sw p) ω ∂μ).toReal) =
      (∑' p, g p.1 * (∫⁻ ω, C p ω ∂μ).toReal) :=
    sw.tsum_eq (fun p => g p.1 * (∫⁻ ω, C p ω ∂μ).toReal)
  rw [tsum_congr hterm, (hs₁.1.add hs₂.1).tsum_sub hs₃.1, hs₁.1.tsum_add hs₂.1, hswap, hs₁.2, hs₃.2]
  rw [two_mul]
  simp only [hCt, hPt]

private theorem latticeValue_second_fourier {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hM : MomentBounds L)
    (hQ0 : ∀ z, 0 ≤ lossQDisp L β z) (hQs : Summable (lossQDisp L β))
    (θ : UnitAddTorus (Fin 6)) :
    (∑' z, lossPDisp L β z) < ⊤ ∧
    latticeValue L (fun z => (mFourier z θ).re) 2 β /
      (flowG L β ^ 2 * chiReal L β ^ 3) =
      2 * (volumeBiased L β (fun K =>
        (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2)).toReal -
        (∑' z, (lossRDisp L β z : ℂ) • mFourier z θ).re /
          (flowG L β ^ 2 * chiReal L β ^ 3) := by
  let g (z : Site) := (mFourier z θ).re
  have hg (z : Site) : ‖g z‖ ≤ 1 := Auxiliary23.abs_re_mFourier_le θ z
  obtain ⟨hp, hdiag⟩ := latticeValue_second_diagrams hL hβ hM hg
  refine ⟨hp, ?_⟩
  have hD (z : Site) : (distinctMass L β z).toReal =
      (squareDisp L β z).toReal - lossQDisp L β z := by
    have hb : distinctMass L β z ≤ squareDisp L β z :=
      (le_add_right le_rfl).trans_eq (squareDisp_decomp hL hβ z)
    have hfin := ne_top_of_le_ne_top (squareDisp_mass hL hβ).ne
      (hb.trans (le_tsum _ z))
    have he := congrArg ENNReal.toReal (squareDisp_decomp hL hβ z)
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hQ0 z)] at he
    linarith
  have hweighted {f : Site → ℝ} (hf : Summable f) (h0 : ∀ z, 0 ≤ f z) :
      Summable fun z => g z * f z :=
    Summable.of_norm_bounded hf fun z => by
      rw [norm_mul, Real.norm_of_nonneg (h0 z)]
      exact mul_le_of_le_one_left (h0 z) (hg z)
  have hS := hweighted (ENNReal.summable_toReal (squareDisp_mass hL hβ).ne)
    (fun _ => ENNReal.toReal_nonneg)
  have hQ := hweighted hQs hQ0
  have hP := hweighted (ENNReal.summable_toReal hp.ne) (fun _ => ENNReal.toReal_nonneg)
  have hR : (∑' z, (lossRDisp L β z : ℂ) • mFourier z θ).re =
      (∑' z, g z * (lossPDisp L β z).toReal) + 2 * ∑' z, g z * lossQDisp L β z := by
    have hn (z : Site) : 0 ≤ lossRDisp L β z :=
      add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (hQ0 z))
    have hs : Summable (lossRDisp L β) := (ENNReal.summable_toReal hp.ne).add (hQs.mul_left 2)
    rw [Complex.re_tsum (Summable.of_norm_bounded hs (fun z => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hn z)]
      exact mul_le_of_le_one_right (hn z) (Auxiliary23.norm_mFourier_apply_le θ z)))]
    have h (z : Site) :
        ((lossRDisp L β z : ℂ) • mFourier z θ).re =
          g z * (lossPDisp L β z).toReal + 2 * (g z * lossQDisp L β z) := by
      rw [smul_eq_mul, Complex.re_ofReal_mul, lossRDisp]
      change (_ + 2 * _) * g z = _
      ring
    simp_rw [h]
    rw [hP.tsum_add (hQ.mul_left 2), tsum_mul_left]
  rw [hdiag, squareDisp_fourier hL hβ, hR]
  simp_rw [hD, mul_sub]
  rw [hS.tsum_sub hQ]
  have hs : (∑' z, (squareDisp L β z).toReal * (mFourier z θ).re) =
      ∑' z, g z * (squareDisp L β z).toReal := tsum_congr fun z => mul_comm _ _
  rw [hs]
  ring

private theorem omega_flow_identified {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L) (hM : MomentBounds L)
    (hQ0 : ∀ z, 0 ≤ lossQDisp L β z) (hQs : Summable (lossQDisp L β))
    (θ : UnitAddTorus (Fin 6)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R := (∑' z, (lossRDisp L β z : ℂ) • mFourier z θ).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    (∑' z, lossPDisp L β z) < ⊤ ∧ DifferentiableWithinAt ℝ ω (Ici 0) β ∧
      timeDeriv L ω β = 2 * N.toReal - R - (2 + gRate L β) * ω β := by
  obtain ⟨hp, hx⟩ := latticeValue_second_fourier hL hβ hM hQ0 hQs θ
  obtain ⟨hd, he⟩ := omega_flow_from_box hL hβ hbox hM θ (differentiable_flowG_from_box hL hβ hbox hM)
  exact ⟨hp, hd, by rw [he, hx]⟩

private theorem omega_zero_frequency {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L) (hM : MomentBounds L) :
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (0 : UnitAddTorus (Fin 6))).re = 1 := by
  have hg (z : Site) : (mFourier z (0 : UnitAddTorus (Fin 6))).re = 1 := by simp [mFourier, fourier_apply]
  have he := (first_fourier_derivative hL hβ hbox hM (0 : UnitAddTorus (Fin 6))).2
  simp_rw [hg] at he
  have hd := (chi_derivative hL hβ).congr_of_eventuallyEq
    (Eventually.of_forall (marked_mass_eq_chi L)) (marked_mass_eq_chi L β)
  have hu := uniqueDiffOn_Ici (0 : ℝ) (β : ℝ) β.coe_nonneg
  have ht := (he.derivWithin hu).symm.trans (hd.derivWithin hu)
  have hden : flowG L β * chiReal L β ^ 2 ≠ 0 := mul_ne_zero
    (Auxiliary243.flowG_pos hL hβ).ne' (pow_ne_zero _ (chiReal_pos (by simpa using hβ)).ne')
  exact (mul_right_cancel₀ hden) (by simpa only [one_mul] using ht)

private theorem contact_zero_frequency_initial {L : ℕ} (hL : 1 ≤ L)
    (hβ : (0 : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L 0 (finLift (attachRate L 0 1)) = 1) :
    (volumeBiased L 0 fun A =>
      (‖contactOperator L 0 (fourierMark (0 : UnitAddTorus (Fin 6))) A‖₊ : ℝ≥0∞) ^ 2).toReal =
      1 + (eta1 L 0).toReal := by
  classical
  let A : Finset Site := {0}
  have hA : cluster (fun _ => false) 0 = (A : Set Site) := by
    ext z
    rw [show z ∈ (A : Set Site) ↔ z = 0 by simp [A]]
    constructor
    · intro hz
      change Relation.ReflTransGen _ _ _ at hz
      induction hz with
      | refl => rfl
      | tail _ he _ => obtain ⟨_, he⟩ := he; cases he
    · rintro rfl
      exact mem_cluster_self _ _
  have hχ : susceptibility L 0 = 1 := by
    simp [Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hχ' : chiReal L 0 = 1 := Auxiliary297.chiReal_zero L
  have hcard : A.card = 1 := by simp [A]
  have hRate : attachRate L 0 1 A = 1 := by
    simpa [volumeBiasedReal, Auxiliary243.percolationMeasure_zero, hA, hcard, hχ', finLift_coe,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using hmean
  have hb : ((0 : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := by simpa using hβ
  have hG0 : 0 < flowG L 0 := by simpa using Auxiliary243.flowG_pos hL hb
  have hG : (attachMoment L 0 A 1).toReal = flowG L 0 := by
    apply (div_eq_one_iff_eq hG0.ne').1
    simpa [attachRate, volumeMoment_one, hcard, hχ] using hRate
  have hmass : ∑' z, squareDisp L 0 z = attachMoment L 0 A 1 ^ 2 := by
    unfold squareDisp
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    have hsum (B : Finset Site) :
        (∑' z, ∑' u, attachMeasure L 0 B u * attachMeasure L 0 B (u+z)) =
          attachMoment L 0 B 1 ^ 2 := by
      rw [tsum_comm]
      calc
        _ = ∑' u, attachMeasure L 0 B u * attachMoment L 0 B 1 := by
          refine tsum_congr fun u => ?_
          rw [ENNReal.tsum_mul_left, ← Auxiliary105.tsum_attachMeasure]
          exact congrArg (attachMeasure L 0 B u * ·)
            ((Equiv.addLeft u).tsum_eq (attachMeasure L 0 B))
        _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary105.tsum_attachMeasure, pow_two]
    simp_rw [hsum]
    rw [tsum_eq_single A]
    · simp [Auxiliary105.bracketAtom, Auxiliary243.percolationMeasure_zero, hA, hcard]
    · intro B hB
      have hBA : (A : Set Site) ≠ (B : Set Site) := fun h => hB (Finset.coe_inj.mp h.symm)
      rw [Auxiliary105.bracketAtom, Auxiliary243.percolationMeasure_zero]
      simp [hA, hBA, Measure.dirac_apply' _ (measurableSet_cluster_eq 0 B)]
  have hzero : (eta1 L 0).toReal = 0 := by
    simp [eta1, hmean, volumeBiased, Auxiliary243.percolationMeasure_zero, lintegral_dirac, hA,
      hχ, hRate, finLift_coe]
  rw [hzero, add_zero, squareDisp_fourier hL hb]
  have hg (z : Site) : (mFourier z (0 : UnitAddTorus (Fin 6))).re = 1 := by simp [mFourier, fourier_apply]
  simp only [hg, mul_one, NNReal.coe_zero, hχ', one_pow]
  rw [← ENNReal.tsum_toReal_eq (fun z =>
    ne_top_of_le_ne_top (squareDisp_mass hL hb).ne (le_tsum _ z)), hmass, ENNReal.toReal_pow,
    hG, div_self (pow_ne_zero _ hG0.ne')]

set_option linter.unusedVariables false in
theorem fourier_attachment_second_evolution_of_inputs
    (h_exact_forcing_identities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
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
    (h_deficit_positivity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
        0 ≤ offDeficit L β U k l x y) ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ), 0 ≤ vertexDeficit L β U x x' y y') ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
        Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
        offDeficit L β U 1 1 x y =
          ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
      (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
      (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
      ∑' z, lossPDisp L β z = lossP L β ∧
      Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
      0 ≤ lossQ L β)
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
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β := by
  have hbox : BoxAgreement L := by
    intro n R x ω hx hy
    unfold Auxiliary1217.boxConfig
    exact ((h_box_truncation L).1 n R x ω hx).2 hy
  have hM : MomentBounds L := fun c hc k =>
    integrable_moment_of_uniform_integrability k ((h_subcritical_uniform_integrability L hL c hc).2.1 k)
  have hdef := h_deficit_positivity L hL β hβ
  have hQ0 := hdef.2.2.2.2.1
  have hPm := hdef.2.2.2.2.2.1
  have hQs := hdef.2.2.2.2.2.2.1
  have hQm := hdef.2.2.2.2.2.2.2.1
  have hF := first_fourier_derivative hL hβ hbox hM θ
  have hPhi := phi_first_evolution hL hβ hbox hM θ
  obtain ⟨hP, hDiff, hEvol⟩ := omega_flow_identified hL hβ hbox hM hQ0 hQs θ
  have hLoss := loss_fourier_summable_and_mass (hPm ▸ hP) hPm hQ0 hQs hQm
  have hden : 0 ≤ flowG L β ^ 2 * chiReal L β ^ 3 :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (chiReal_pos (by simpa using hβ)).le _)
  refine ⟨hF.1, hLoss.1, contact_square_lt_top hL hβ θ, hPhi.1, hDiff, hPhi.2, hEvol, ?_, ?_⟩
  · dsimp only
    rw [abs_div, abs_of_nonneg hden, hLoss.2.2]
    exact div_le_div_of_nonneg_right (hLoss.2.1 θ) hden
  dsimp only
  by_cases hpos : 0 < β
  · rw [hLoss.2.2, (h_exact_forcing_identities L hL β hpos hβ).1.2.2.2.2]
    ring
  · have hb0 : β = 0 := le_antisymm (le_of_not_gt hpos) bot_le
    subst β
    let ω₀ (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z (0 : UnitAddTorus (Fin 6))).re
    have hw : ω₀ 0 = 1 := omega_zero_frequency hL hβ hbox hM
    have hd : HasDerivWithinAt ω₀ 0 (Ici 0) 0 := by
      have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Ici 0) 0 :=
        hasDerivWithinAt_const _ _ _
      refine hc.congr_of_eventuallyEq ?_ hw
      filter_upwards [eventually_subcritical hβ, self_mem_nhdsWithin] with x hx hx0
      simpa only [ω₀, Real.coe_toNNReal x hx0] using omega_zero_frequency hL hx hbox hM
    have ht : timeDeriv L ω₀ 0 = 0 := by
      rw [timeDeriv_eq _ le_rfl (by simpa using hβ), hd.derivWithin (uniqueDiffOn_Ici 0 _ le_rfl), zero_div]
    have hn := (attachment_normalization_of_inputs h_merger_generator_deriv
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE) hL hβ).2.2.2.1
    have hN := contact_zero_frequency_initial hL (by simpa using hβ) hn
    have hs := (omega_flow_identified hL hβ hbox hM hQ0 hQs (0 : UnitAddTorus (Fin 6))).2.2
    change timeDeriv L ω₀ 0 = _ - _ - (2 + gRate L 0) * ω₀ 0 at hs
    rw [ht, hN, hw] at hs
    simp only [NNReal.coe_zero] at hs ⊢
    linarith

end Z6
