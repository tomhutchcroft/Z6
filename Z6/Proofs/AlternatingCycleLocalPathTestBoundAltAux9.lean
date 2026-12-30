module

public import Mathlib
public import Z6.Defs.Sec6
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux5
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux8
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux6
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux7
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4

/-!
# The complementary physical run
Summing the internal vertices of the complementary run yields the kernel with exactly one
cardinality factor at each endpoint.
-/

public section
open MeasureTheory UnitAddTorus Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
noncomputable section

private def aux29_gapParity (d : ℕ) : Fin (d+1) ⊕ Fin d ≃ Fin (2*d+1) where
  toFun := Sum.elim (fun j => ⟨2*j.val, by omega⟩) (gapInsideEven d)
  invFun i := if h : i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
  left_inv := by
    rintro (j | j)
    · dsimp only [Sum.elim_inl]
      rw [dite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · dsimp [gapInsideEven]
      split_ifs with h
      · omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := by
    intro j
    dsimp only
    split_ifs with h <;> apply Fin.ext <;> dsimp [gapInsideEven] <;> omega

private abbrev aux29_endpoints {d : ℕ} (A C : Finset Auxiliary170.Site)
    (V : Fin d → Finset Auxiliary170.Site) : Fin (d+2) → Finset Auxiliary170.Site :=
  Fin.cons A (Fin.snoc V C)

private theorem aux29_endpoints_mid {d : ℕ} (A C : Finset Auxiliary170.Site)
    (V : Fin d → Finset Auxiliary170.Site) (j : Fin d) :
    aux29_endpoints A C V j.succ.castSucc = V j := by
  rw [Fin.castSucc_succ, aux29_endpoints, Fin.cons_succ, Fin.snoc_castSucc]

private theorem aux29_Kpos_one (L : ℕ) (β : ℝ≥0) (A C : Finset Auxiliary170.Site) :
    Auxiliary170.Kpos L β 0 (fun _ => 1) A C =
      ∑' E : Finset Auxiliary170.Site, ∑' l, ∑' r, Auxiliary170.J L β A E C (fun _ => 1) l r := by
  simp only [Auxiliary170.Kpos, pow_zero, ENNReal.ofReal_one, one_mul]

private theorem aux29_clusterIndicator_even (L : ℕ) (β : ℝ≥0) (G : ContactGraph)
    (U : Tuple G) (i : Fin G.n) (hi : G.odd i = false) :
    (∫⁻ ω, clusterIndicator G U i ω ∂percolationMeasure L β) = Auxiliary93.shapeProb L β ∅ (U i) := by
  change (∫⁻ ω, clusterIndicator G U i ω ∂percolationMeasure L β) =
    percolationMeasure L β {ω | (U i : Set Auxiliary170.Site) ∈ clustersOff ∅ ω}
  simp only [clusterIndicator, hi, Bool.false_eq_true, ite_false, Auxiliary170.clustersOff_empty]
  have hm : MeasurableSet {ω : Conf | (U i : Set Auxiliary170.Site) ∈ clusters ω} := by
    simpa only [Auxiliary170.clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (U i)
  exact lintegral_indicator_one hm

private theorem aux29_gap_raw (L : ℕ) (β : ℝ≥0) (u d : ℕ) (s : Fin (2*(u+(d+1))))
    (hs : (g u d).odd s = false) (A : Fin (2*u+1) → Finset Auxiliary170.Site) :
    gapWeight (g := g u d) (p := p u) L β (vertexEquiv u d s) (edgeEquiv u d s) A =
      ∑' V : Fin d → Finset Auxiliary170.Site,
        let B := aux29_endpoints (A (Fin.last (2*u))) (A (pRoot u)) V
        (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
          ∏ j : Fin (d+1), Auxiliary170.Kpos L β 0 (fun _ => 1) (B j.castSucc) (B j.succ) := by
  unfold gapWeight
  rw [tsum_joinPi (aux29_gapParity d)]
  rw [tsum_comm]
  refine tsum_congr fun V => ?_
  let B := aux29_endpoints (A (Fin.last (2*u))) (A (pRoot u)) V
  have hE (O : Fin (d+1) → Finset Auxiliary170.Site) (j : Fin (d+2)) :
      joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V) (gapEven u d s j) = B j := by
    refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) j
    · rw [gapEven_zero, joinPi_left]
      rfl
    · rw [Fin.succ_last, gapEven_last, joinPi_left]
      simp [B, aux29_endpoints]
    · have e : k.castSucc.succ = k.succ.castSucc := Fin.castSucc_succ k
      rw [e, gapEven_inside, joinPi_right]
      exact (joinPi_right (aux29_gapParity d) O V k).trans (aux29_endpoints_mid _ _ _ _).symm
  have hO (O : Fin (d+1) → Finset Auxiliary170.Site) (j : Fin (d+1)) :
      joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V) (gapOdd u d s j) = O j :=
    (joinPi_right (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V) _).trans
      (joinPi_left (aux29_gapParity d) O V j)
  have he (O : Fin (d+1) → Finset Auxiliary170.Site) (j : Fin d) :
      (∫⁻ ω, clusterIndicator (g u d) (joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V))
        (vertexEquiv u d s (.inr (gapInsideEven d j))) ω ∂percolationMeasure L β) =
        Auxiliary93.shapeProb L β ∅ (V j) := by
    rw [← gapEven_inside]
    rw [aux29_clusterIndicator_even L β _ _ _ (odd_gapEven u d s hs _)]
    erw [hE O j.succ.castSucc]
    exact congrArg (Auxiliary93.shapeProb L β ∅) (aux29_endpoints_mid _ _ _ _)
  have ho (O : Fin (d+1) → Finset Auxiliary170.Site) (j : Fin (d+1)) (l r : Auxiliary170.EdgeLabels) :
      (∫⁻ ω, clusterIndicator (g u d) (joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V))
        (gapOdd u d s j) ω ∂percolationMeasure L β) =
      ∫⁻ ω, Auxiliary170.offTest (B j.castSucc ∪ B j.succ) (O j) (fun _ => 1) l.2 r.1 ω
        ∂percolationMeasure L β := by
    let U := joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V)
    change (∫⁻ ω, clusterIndicator (g u d) U (gapOdd u d s j) ω ∂_) = _
    simp only [clusterIndicator, odd_gapOdd u d s hs, ite_true, Auxiliary170.offTest, ENNReal.coe_one]
    apply lintegral_congr
    intro ω
    erw [evenNeighbourUnion_gap u d s hs U j]
    erw [show U (gapEven u d s j.castSucc) = B j.castSucc from hE O _, 
      show U (gapEven u d s j.succ) = B j.succ from hE O _,
      show U (gapOdd u d s j) = O j from hO O _]
  have hlabels (O : Fin (d+1) → Finset Auxiliary170.Site) :
      let U := joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V)
      (∑' l : Fin (2*(d+1)) → Auxiliary170.EdgeLabels,
        (∏ j, Auxiliary170.edgeWeight L (U ((g u d).ends (edgeEquiv u d s (.inr j))).1)
          (U ((g u d).ends (edgeEquiv u d s (.inr j))).2) (l j)) *
        (∏ j, ∫⁻ ω, clusterIndicator (g u d) U (vertexEquiv u d s (.inr j)) ω ∂percolationMeasure L β)) =
      (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
        ∏ j : Fin (d+1), ∑' l, ∑' r, Auxiliary170.J L β (B j.castSucc) (O j) (B j.succ) (fun _ => 1) l r := by
    dsimp only
    let U := joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V)
    let F (l : Fin (2*(d+1)) → Auxiliary170.EdgeLabels) :=
      (∏ j, Auxiliary170.edgeWeight L (U ((g u d).ends (edgeEquiv u d s (.inr j))).1)
        (U ((g u d).ends (edgeEquiv u d s (.inr j))).2) (l j)) *
      (∏ j, ∫⁻ ω, clusterIndicator (g u d) U (vertexEquiv u d s (.inr j)) ω ∂percolationMeasure L β)
    let H (j : Fin (d+1)) (l r) := Auxiliary170.J L β (B j.castSucc) (O j) (B j.succ) (fun _ => 1) l r
    have eh (l) : F l = (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
        ∏ j, H j (l (Auxiliary170.even j)) (l (Auxiliary170.odd j)) := by
      unfold F
      rw [← (aux29_gapParity d).prod_comp (fun j => ∫⁻ ω, clusterIndicator (g u d) U
        (vertexEquiv u d s (.inr j)) ω ∂percolationMeasure L β), Fintype.prod_sum_type]
      rw [Auxiliary170.prod_pairs (fun j => Auxiliary170.edgeWeight L
        (U ((g u d).ends (edgeEquiv u d s (.inr j))).1)
        (U ((g u d).ends (edgeEquiv u d s (.inr j))).2) (l j))]
      have hCE : (∏ j : Fin d, ∫⁻ ω, clusterIndicator (g u d) U
          (vertexEquiv u d s (.inr (aux29_gapParity d (.inr j)))) ω ∂percolationMeasure L β) =
          ∏ j, Auxiliary93.shapeProb L β ∅ (V j) :=
        Finset.prod_congr rfl fun j _ => he O j
      have hCO : (∏ j : Fin (d+1), ∫⁻ ω, clusterIndicator (g u d) U
          (vertexEquiv u d s (.inr (aux29_gapParity d (.inl j)))) ω ∂percolationMeasure L β) =
          ∏ j, ∫⁻ ω, Auxiliary170.offTest (B j.castSucc ∪ B j.succ) (O j) (fun _ => 1)
            (l (Auxiliary170.even j)).2 (l (Auxiliary170.odd j)).1 ω ∂percolationMeasure L β :=
        Finset.prod_congr rfl fun j _ => ho O j _ _
      rw [hCE, hCO]
      simp only [gapLeft_ends u d s, gapRight_ends u d s, U, hE, hO]
      conv_lhs =>
        rw [← mul_assoc, mul_comm _ (∏ j, Auxiliary93.shapeProb L β ∅ (V j)),
          ← Finset.prod_mul_distrib]
      rfl
    change (∑' l, F l) = _
    simp_rw [eh]
    rw [ENNReal.tsum_mul_left, Auxiliary170.row_split H]
  have hsum : (∑' O, ∑' l : Fin (2*(d+1)) → Auxiliary170.EdgeLabels,
      let U := joinPi (vertexEquiv u d s) A (joinPi (aux29_gapParity d) O V)
      (∏ j, Auxiliary170.edgeWeight L (U ((g u d).ends (edgeEquiv u d s (.inr j))).1)
        (U ((g u d).ends (edgeEquiv u d s (.inr j))).2) (l j)) *
      (∏ j, ∫⁻ ω, clusterIndicator (g u d) U (vertexEquiv u d s (.inr j)) ω ∂percolationMeasure L β)) =
      ∑' O : Fin (d+1) → Finset Auxiliary170.Site, (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
        ∏ j : Fin (d+1), ∑' l, ∑' r, Auxiliary170.J L β (B j.castSucc) (O j) (B j.succ) (fun _ => 1) l r :=
    tsum_congr hlabels
  erw [hsum]
  rw [ENNReal.tsum_mul_left, Auxiliary170.prod_tsum_weights (fun j E =>
    ∑' l, ∑' r, Auxiliary170.J L β (B j.castSucc) E (B j.succ) (fun _ => 1) l r)]
  simp only [B, aux29_Kpos_one]

private theorem aux29_gap_chain {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) (A C : Auxiliary170.Shape) :
    (∑' V : Fin d → Finset Auxiliary170.Site,
      let B := aux29_endpoints A.val C.val V
      (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
        ∏ j : Fin (d+1), Auxiliary170.Kpos L β 0 (fun _ => 1) (B j.castSucc) (B j.succ)) =
      ENNReal.ofReal ((flowG L β * chiReal L β) ^ (2*(d+1)) / chiReal L β) *
        ((A.val.card : ℝ≥0∞) * C.val.card) * Auxiliary1294.run L β d A C := by
  let F (V : Fin d → Finset Auxiliary170.Site) :=
    let B := aux29_endpoints A.val C.val V
    (∏ j, Auxiliary93.shapeProb L β ∅ (V j)) *
      ∏ j : Fin (d+1), Auxiliary170.Kpos L β 0 (fun _ => 1) (B j.castSucc) (B j.succ)
  change (∑' V, F V) = _
  rw [Auxiliary170.tsum_shape F (fun V i hi => by
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact Auxiliary93.shapeProb_empty ..), zero_mul])]
  rw [← Auxiliary1294.chain_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun V => ?_
  let E (j : Fin (d+1)) := Fin.cons (α := fun _ => Auxiliary170.Shape) A V j
  let H (j : Fin (d+1)) := Fin.snoc (α := fun _ => Auxiliary170.Shape) V C j
  let card (J : Auxiliary170.Shape) : ℝ≥0∞ := J.val.card
  let χ := susceptibility L β
  let G := ENNReal.ofReal (flowG L β)
  let sc := ENNReal.ofReal ((flowG L β * chiReal L β) ^ (2*(d+1)) / chiReal L β)
  let den := ∏ j, ENNReal.ofReal (Auxiliary1294.den L β (E j) (H j))
  let P := ∏ j, Auxiliary93.shapeProb L β ∅ (V j).val
  let K := ∏ j, Auxiliary170.Kpos L β 0 (fun _ => 1) (E j).val (H j).val
  have hg := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hχ' : ENNReal.ofReal (chiReal L β) = χ := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hχ0 : χ ≠ 0 := by rw [← hχ']; exact (ENNReal.ofReal_pos.mpr hχ).ne'
  have hχfin : χ ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hD (j : Fin (d+1)) : ENNReal.ofReal (Auxiliary1294.den L β (E j) (H j)) =
      (G^2 * χ) * card (E j) * card (H j) := by
    simp only [Auxiliary1294.den, ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β ^ 2 * chiReal L β *
      (E j).val.card), ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β ^ 2 * chiReal L β),
      ENNReal.ofReal_mul (sq_nonneg (flowG L β)), ENNReal.ofReal_pow hg.le,
      hχ', ENNReal.ofReal_natCast, card, G]
  have hden : den * χ^d = sc * (card A * card C) * (∏ j, card (V j))^2 := by
    have hsc : sc = G^(2*(d+1)) * χ^(d+1+d) := by
      unfold sc
      rw [ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_pow (mul_nonneg hg.le hχ.le),
        ENNReal.ofReal_mul hg.le, hχ', mul_pow, mul_div_assoc]
      congr 1
      rw [show 2*(d+1) = (d+1+d)+1 by omega, pow_succ, ENNReal.mul_div_cancel_right hχ0 hχfin]
    have hden' : den = (G^2*χ)^(d+1) * (card A * ∏ j, card (V j)) *
        ((∏ j, card (V j)) * card C) := by
      unfold den
      simp_rw [hD]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [E]
        rw [Fin.prod_univ_succ]
        simp
      · dsimp only [H]
        rw [Fin.prod_univ_castSucc]
        simp
    rw [hden', hsc, mul_pow, ← pow_mul, pow_add χ (d+1) d]
    ring
  have hden0 : den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (ENNReal.ofReal_pos.mpr (Auxiliary1294.den_pos hL hb _ _)).ne'
  have hdenfin : den ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hcancel : sc * (card A * card C) * (∏ j, card (V j)) ^ 2 * (χ^d)⁻¹ * den⁻¹ = 1 := by
    rw [← hden, mul_assoc den, ENNReal.mul_inv_cancel (pow_ne_zero _ hχ0)
      (ENNReal.pow_ne_top hχfin), mul_one, ENNReal.mul_inv_cancel hden0 hdenfin]
  have hcast (j : Fin (d+1)) :
      aux29_endpoints A.val C.val (fun j => (V j).val) j.castSucc = (E j).val ∧
      aux29_endpoints A.val C.val (fun j => (V j).val) j.succ = (H j).val := by
    constructor
    · refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · rw [aux29_endpoints_mid]; simp [E]
    · simp only [aux29_endpoints, Fin.cons_succ, H]
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  have hF : F (fun j => (V j).val) = P*K := by
    have hprod : (∏ j : Fin (d+1), Auxiliary170.Kpos L β 0 (fun _ => 1)
        (aux29_endpoints A.val C.val (fun i => (V i).val) j.castSucc)
        (aux29_endpoints A.val C.val (fun i => (V i).val) j.succ)) = K :=
      Finset.prod_congr rfl fun j _ => by rw [(hcast j).1, (hcast j).2]
    exact congrArg (P * ·) hprod
  rw [hF]
  change P*K = sc * (card A * card C) * ((∏ i, Auxiliary1294.μ L β (V i)) *
    ∏ j, Auxiliary1294.edge L β (E j) (H j))
  simp only [Auxiliary1294.μ, Auxiliary1294.edge, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow,
    ← ENNReal.inv_pow]
  rw [← ENNReal.prod_inv_distrib (fun _ _ _ _ _ => .inr ENNReal.ofReal_ne_top)]
  change P*K = sc * (card A * card C) * (((∏ j, card (V j)) ^ 2 * P * (χ^d)⁻¹) * (K * den⁻¹))
  calc
    _ = P*K*1 := by simp
    _ = _ := by rw [← hcancel]; ac_rfl

private theorem aux29_mark_apply (n : ℕ) (r i : Fin (n+1)) :
    markVector [r, Fin.last n] i = (if r = i then 1 else 0) + (if Fin.last n = i then 1 else 0) := by
  by_cases h : r = i <;> by_cases h' : Fin.last n = i <;> simp [markVector, h, h']

private theorem aux29_path_marks (n : ℕ) (r : Fin (n+1)) :
    (∑ i, markVector [r, Fin.last n] i) = 2 := by
  simp only [aux29_mark_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem aux29_path_card (n : ℕ) (r : Fin (n+1)) (A : Fin (n+1) → Finset Auxiliary170.Site) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ markVector [r, Fin.last n] i) =
      ((A r).card : ℝ≥0∞) * (A (Fin.last n)).card := by
  simp only [aux29_mark_apply, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq, Finset.mem_univ, ite_true]

private theorem aux29_path_raw_finite {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (u : ℕ) (F : Test (p u))
    (hF : ∀ η A ℓ, F η A ℓ ≤ 1) :
    exposureSum L β (p u) (pRoot u) (lawIe (p u)) (etaIe (p u))
      (markVector [pRoot u, Fin.last (2*u)]) (fun η A ℓ _ => F η A ℓ) < ⊤ := by
  refine lt_of_le_of_lt (Auxiliary164.exposure_mono L β _ _ _ _ _ _ _ fun η A ℓ _ => hF η A ℓ) ?_
  by_cases hu : u = 0
  · subst u
    apply Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (Or.inr ⟨0,false,rfl⟩)) _ _ ∅
    intro ω A hA
    refine ⟨by simp, fun i _ => ?_⟩
    have hi : (p 0).odd i = false := by
      have hh : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simp [p, ContactGraph.path, hh]
    simpa only [Finset.biUnion_empty, Auxiliary170.clustersOff_empty] using hA.1 i hi
  · have hroot : (p u).odd (pRoot u) = false := rfl
    have hinc : Auxiliary1292.Incident (p u) := by
      intro i
      have hi : i.val < 2*u+1 := i.isLt
      by_cases hn : i.val < 2*u
      · exact ⟨⟨i.val, hn⟩, Or.inl rfl⟩
      · have hp : 0 < i.val := by omega
        exact ⟨⟨i.val - 1, by change i.val - 1 < 2*u; omega⟩, Or.inr (Fin.ext (by change i.val - 1 + 1 = i.val; omega))⟩
    exact Auxiliary1292.raw_lt hb hroot hinc (Or.inr ⟨2*u,false,rfl⟩) _

private noncomputable def aux29_row_on (L : ℕ) (β : ℝ≥0) (A : Finset Auxiliary170.Site) : ℝ≥0∞ :=
  if h : A.Nonempty then Auxiliary1294.row L β ⟨A,h⟩ else ⊤

private abbrev aux29_good (L : ℕ) (β : ℝ≥0) (u : ℕ) (b : ℝ) (A : Tuple (p u)) :=
  aux29_row_on L β (A (pRoot u)) ≤ ENNReal.ofReal b ∧
    aux29_row_on L β (A (Fin.last (2*u))) ≤ ENNReal.ofReal b

private theorem aux29_good_piece {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hξ : 0 < corrLength L β) (hx : 0 < flowLambda L β)
    (hlam : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (u d : ℕ) (s : Fin (2*(u+(d+1)))) (hs : (g u d).odd s = false)
    (F : Test (p u)) (hF : ∀ A ℓ, Measurable fun η => F η A ℓ) (hF1 : ∀ η A ℓ, F η A ℓ ≤ 1)
    {R b : ℝ} (hR : 0 ≤ R) (hb' : 0 < b)
    (hsum : ∀ θ A C, Summable (Auxiliary1294.wave L β θ A C))
    (hprod : ∀ θ j A C, Summable (Auxiliary1294.step L β θ (Auxiliary1294.power L β θ j) A C))
    (hcoeff : ∀ A C z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, Auxiliary1294.power L β θ d A C * conj (mFourier z θ)‖ₑ ≤
        ENNReal.ofReal R * Auxiliary1294.row L β A * Auxiliary1294.row L β C) :
    exposureIe L β (g u d) s (fun _ => 0) (fun η A ℓ _ =>
      if aux29_good L β u b (fun j => A (vertexEquiv u d s (.inl j))) then
        F (fun j => η (vertexEquiv u d s (.inl j))) (fun j => A (vertexEquiv u d s (.inl j)))
          (ℓ ∘ fun j => edgeEquiv u d s (.inl j)) else 0) ≤
      R / continuumC4 * b ^ 2 *
      exposureIe L β (p u) (pRoot u) (markVector [pRoot u, Fin.last (2*u)]) (fun η A ℓ _ => F η A ℓ) := by
  have hspace : ∀ A C : Auxiliary170.Shape, Auxiliary1294.run L β d A C ≤
      ENNReal.ofReal (R / corrLength L β ^ 6) * Auxiliary1294.row L β A * Auxiliary1294.row L β C := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hξ 6)]
    exact spatial_run hL hb hξ hsum hprod d R hcoeff
  let Fgood : Test (p u) := fun η A ℓ => if aux29_good L β u b A then F η A ℓ else 0
  have hFg A ℓ : Measurable (fun η => Fgood η A ℓ) := by
    unfold Fgood
    split_ifs
    · exact hF _ _
    · exact measurable_const
  let rawPath := exposureSum L β (p u) (pRoot u) (lawIe (p u)) (etaIe (p u))
    (markVector [pRoot u, Fin.last (2*u)]) (fun η A ℓ _ => F η A ℓ)
  let G := flowG L β
  let χ := chiReal L β
  let scale := (G*χ)^(2*(d+1)) / χ * (R/corrLength L β^6) * b^2
  have hG := Auxiliary243.flowG_pos hL hb
  have hscale : 0 ≤ scale := by dsimp [scale, G, χ]; positivity
  let rawCycle := exposureSum L β (g u d) s (lawIe (g u d)) (etaIe (g u d)) (fun _ => 0)
    (fun η A ℓ _ => Fgood (fun j => η (vertexEquiv u d s (.inl j))) (fun j => A (vertexEquiv u d s (.inl j)))
      (ℓ ∘ fun j => edgeEquiv u d s (.inl j)))
  have hraw : rawCycle ≤ ENNReal.ofReal scale * rawPath := by
    unfold rawCycle rawPath
    have hc := raw_glue (g := g u d) (p := p u) L β (vertexEquiv u d s) (edgeEquiv u d s)
      (odd_vertexLeft u d s hs) (evenNeighbourUnion_left u d s hs) (edgeLeft_ends u d s)
      (pRoot u) Fgood hFg
    erw [start_relative u d s] at hc
    erw [hc, raw_atom L β (p u) (pRoot u) _ F hF, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : (0 : Auxiliary170.Site) ∈ A (pRoot u)
    · simp only [hA, ite_true]
      by_cases hg : aux29_good L β u b A
      · have hf : testedLaw L β (p u) Fgood A = testedLaw L β (p u) F A := by
          funext l
          unfold testedLaw Fgood
          apply lintegral_congr
          intro ω
          erw [ite_eq_left hg]
        erw [hf, aux29_gap_raw L β u d s hs A]
        have hnon (D : Finset Auxiliary170.Site) (hD : aux29_row_on L β D ≤ ENNReal.ofReal b) : D.Nonempty := by
          by_contra hh
          simp [aux29_row_on, hh] at hD
        let A₀ : Auxiliary170.Shape := ⟨A (pRoot u), hnon _ hg.1⟩
        let A₁ : Auxiliary170.Shape := ⟨A (Fin.last (2*u)), hnon _ hg.2⟩
        have hA₀ : Auxiliary1294.row L β A₀ ≤ ENNReal.ofReal b := by
          simpa only [aux29_row_on, dite_eq_left A₀.property, A₀] using hg.1
        have hA₁ : Auxiliary1294.row L β A₁ ≤ ENNReal.ofReal b := by
          simpa only [aux29_row_on, dite_eq_left A₁.property, A₁] using hg.2
        have hrun := (hspace A₁ A₀).trans
          (mul_le_mul' (mul_le_mul_right hA₁ (ENNReal.ofReal (R / corrLength L β ^ 6))) hA₀)
        rw [aux29_gap_chain hL hb d A₁ A₀]
        refine (ENNReal.div_le_div_right (mul_le_mul_right
          (mul_le_mul_right hrun _) _) _).trans_eq ?_
        unfold vol
        erw [aux29_path_card (2*u) (pRoot u) A]
        have hscale' : ENNReal.ofReal scale =
            ENNReal.ofReal ((G*χ)^(2*(d+1))/χ) *
              ENNReal.ofReal (R/corrLength L β^6) * (ENNReal.ofReal b)^2 := by
          have hs1 : 0 ≤ (G*χ)^(2*(d+1))/χ :=
            div_nonneg (pow_nonneg (mul_nonneg hG.le hχ.le) _) hχ.le
          have hs2 : 0 ≤ R/corrLength L β^6 := by positivity
          unfold scale
          rw [ENNReal.ofReal_mul (mul_nonneg hs1 hs2), ENNReal.ofReal_mul hs1,
            ENNReal.ofReal_pow hb'.le]
        rw [hscale']
        simp only [sq, div_eq_mul_inv, A₀, A₁, G, χ]
        ac_rfl
      · have hf : ∀ l, testedLaw L β (p u) Fgood A l = 0 := by
          intro l
          unfold testedLaw Fgood
          have hf : (fun ω : Env (p u) => (∏ i, clusterIndicator (p u) A i (ω (some i))) *
              (if aux29_good L β u b A then F (etaIe (p u) ω A) A l else 0)) = fun _ => 0 := by
            funext ω
            erw [ite_eq_right hg]
            exact mul_zero _
          rw [hf, lintegral_zero]
        simp [hf]
    · simp [hA]
  have hpf : rawPath ≠ ⊤ := (aux29_path_raw_finite hb u F hF1).ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpf) hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hscale] at hr
  let U := exposureUnit L β (g u d) (fun _ => 0)
  let T := exposureUnit L β (p u) (markVector [pRoot u, Fin.last (2*u)])
  have hU' : U = χ * (G*χ)^(2*(u+(d+1))) * flowLambda L β * zetaReal L β^(-(2:ℤ)) := by
    simp [U, exposureUnit, ContactGraph.cycle, cycleUnitU, χ, G]
  have hT' : T = χ * (G*χ)^(2*u) := by
    unfold T exposureUnit
    change cycleUnitT L β (2*u) * zetaReal L β^(((∑ i, markVector [pRoot u, Fin.last (2*u)] i : ℕ) : ℤ)-2) = _
    rw [aux29_path_marks]
    simp [cycleUnitT, χ, G]
  have hU : 0 < U := by rw [hU']; dsimp [χ, G]; positivity
  have hT : 0 < T := by rw [hT']; dsimp [χ, G]; positivity
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hp : (G*χ)^(2*(u+(d+1))) = (G*χ)^(2*u) * (G*χ)^(2*(d+1)) := by
    rw [Nat.mul_add, pow_add]
  have hratio : scale * T / U = R / continuumC4 * b^2 := by
    rw [hU', hT', hp]
    have hu : χ * flowLambda L β * zetaReal L β ^ (-(2 : ℤ)) =
        continuumC4 / corrLength L β^6 := aux29_cycle_unit_identity hχ hζ hξ hlam
    rw [show χ * ((G * χ) ^ (2 * u) * (G * χ) ^ (2 * (d + 1))) * flowLambda L β *
        zetaReal L β ^ (-(2 : ℤ)) = (G*χ)^(2*u) * (G*χ)^(2*(d+1)) *
          (χ * flowLambda L β * zetaReal L β ^ (-(2 : ℤ))) by ring, hu]
    dsimp [scale, G, χ]
    field_simp
  change rawCycle.toReal / U ≤ _ * (rawPath.toReal / T)
  exact (div_le_div_of_nonneg_right hr hU.le).trans_eq (by
    rw [← hratio]; field_simp)

end
end Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
