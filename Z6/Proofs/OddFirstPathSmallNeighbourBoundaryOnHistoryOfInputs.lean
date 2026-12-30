module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundary
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux2

/-!
# Small neighbour rate of the odd-first path on a history window

The three premises are the statements of the graph truncation on a history window, of the window
comparisons on a history window and of the odd-first distinct graph comparison, each written out
as a closed proposition.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2749
open Auxiliary1024 Auxiliary164
noncomputable section

/-- Markov bound on the large clusters at the threshold j^Γ ζ. -/
theorem conc_cj {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (Γ j : ℝ)
    (hj : 0 < j) (hG : 0 < flowG L β) (U : Finset Site) (z : Site) :
    ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) *
      percolationMeasure L β {ω | ENNReal.ofReal (j ^ Γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤
    ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      j ^ (-Γ) / zetaReal L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hτ : 0 < j ^ Γ * zetaReal L β := mul_pos (Real.rpow_pos_of_pos hj _) hζ
  have hs := susc_markov (L := L) (β := β) U z (ENNReal.ofReal (j ^ Γ * zetaReal L β))
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [hχe] at hs
  set μ := percolationMeasure L β {ω | ENNReal.ofReal (j ^ Γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} with hμ
  set τ := j ^ Γ * zetaReal L β with hτdef
  have hcap : 0 ≤ flowG L β ^ (3 / 2 : ℝ) * chiReal L β := by positivity
  have h1 : ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) =
      ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * ENNReal.ofReal τ := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hτ.ne']
  calc ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) * μ
      = ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * (ENNReal.ofReal τ * μ) := by
        rw [h1]; ring
    _ ≤ ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) *
          ENNReal.ofReal (chiReal L β) := mul_le_mul_right hs _
    _ = ENNReal.ofReal (((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * chiReal L β) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
        congr 1
        rw [rpow_three_halves _ hG, hτdef, Real.rpow_neg hj.le]
        field_simp

/-- The bound on `β sqrt G G χ^2 / ζ` from the block: c₀ ≤ V, G ≤ C₀, β ≤ 2. -/
theorem conc_dj {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hG : 0 < flowG L β) (hGC : flowG L β ≤ C₀) (hcV : c₀ ≤ flowV L β)
    (hb2 : (β : ℝ) ≤ 2) :
    (β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 / zetaReal L β ≤
      (2 * C₀ ^ 2 / c₀) / Real.sqrt (flowG L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hs : 0 < Real.sqrt (flowG L β) := Real.sqrt_pos.mpr hG
  have hss : Real.sqrt (flowG L β) * Real.sqrt (flowG L β) = flowG L β := Real.mul_self_sqrt hG.le
  have hV' : c₀ * chiReal L β ^ 2 ≤ zetaReal L β := by
    have := hcV
    unfold flowV at this
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  rw [div_le_div_iff₀ hζ hs]
  have hb0 : 0 ≤ (β : ℝ) := β.coe_nonneg
  have h1 : (β : ℝ) * flowG L β ^ 2 ≤ 2 * C₀ ^ 2 :=
    mul_le_mul hb2 (pow_le_pow_left₀ hG.le hGC 2) (sq_nonneg _) (by norm_num)
  have h2 : (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 ≤ 2 * C₀ ^ 2 * chiReal L β ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h3 : 2 * C₀ ^ 2 * chiReal L β ^ 2 ≤ (2 * C₀ ^ 2 / c₀) * zetaReal L β := by
    have h4 : 2 * C₀ ^ 2 * chiReal L β ^ 2 = (2 * C₀ ^ 2 / c₀) * (c₀ * chiReal L β ^ 2) := by
      field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left hV' (by positivity)
  calc (β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 * Real.sqrt (flowG L β)
      = (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 := by
        calc _ = (β : ℝ) * (Real.sqrt (flowG L β) * Real.sqrt (flowG L β)) * flowG L β *
              chiReal L β ^ 2 := by ring
          _ = _ := by rw [hss]; ring
    _ ≤ _ := h2.trans h3

/-- The cost statement of one job on the history window. -/
abbrev CostQ (t : ℕ) (Γ : ℝ) (jb : Job t) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  good jb.1 → cost L β (Auxiliary2721.cutOf L β j Γ) jb < ⊤ ∧
    (cost L β (Auxiliary2721.cutOf L β j Γ) jb).toReal / cycleUnitT L β (t + 1) ≤
      C * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)

/-- The cycle bound of one quotient graph, from the graph truncation conclusion. -/
theorem cyc_of_clu {t : ℕ} {Γ : ℝ} {v : ℕ} {u w : Fin (t + 1) → Fin v} {r : Fin v}
    {a : Fin v → ℕ} (hsum : ∑ i, a i = 2)
    (hon : ∃ jp, Relation.ReflTransGen (fun x y => ∃ k, k ≠ jp ∧
      ((u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x))) (u jp) (w jp))
    {C : ℝ} {L : ℕ} {j : ℝ} {β : ℝ≥0}
    (h : Auxiliary2721.CluQ v (t + 1) u w r a Γ 1 C L j β) :
    let g : ContactGraph := ⟨v, t + 1, fun jp => (u jp, w jp), fun _ => false, false⟩
    full L β g r a (Auxiliary2721.cutOf L β j Γ) < ⊤ ∧
      (full L β g r a (Auxiliary2721.cutOf L β j Γ)).toReal / cycleUnitT L β (t + 1) ≤
        C * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ) := by
  intro g
  obtain ⟨h1, -, -, h4, -⟩ := h
  have hu : exposureUnit L β g a = cycleUnitT L β (t + 1) := by
    simp [exposureUnit, g, hsum]
  constructor
  · exact lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _
      (fun _ _ _ _ => 1) (Auxiliary164.withCutoff_le_one L β g a _ (fun _ _ _ _ => 1)
        fun _ _ _ _ => le_rfl)) h1
  · have he := h4 hon
    change (full L β g r a _).toReal / exposureUnit L β g a ≤ _ at he
    rw [hu, Nat.cast_add, Nat.cast_one] at he
    exact he

/-- The window family of the cost of one job. -/
theorem fam_cost {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {t : ℕ} {Γ : ℝ}
    (hclu : ∀ (v : ℕ) (u w : Fin (t + 1) → Fin v) (r : Fin v), (∀ k, u k ≠ w k) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      ∀ a : Fin v → ℕ, 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2721.CluQ v (t + 1) u w r a Γ 1))
    (jb : Job t) : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CostQ t Γ jb) := by
  obtain ⟨d, b⟩ := jb
  refine Auxiliary2721.fam'_forall (Q := fun _ C L j β => cost L β (Auxiliary2721.cutOf L β j Γ) ⟨d, b⟩ < ⊤ ∧
    (cost L β (Auxiliary2721.cutOf L β j Γ) ⟨d, b⟩).toReal / cycleUnitT L β (t + 1) ≤
      C * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) ?_
  intro hd
  have h2 := degree_two d b
  have hfam := hclu b.1.val (leftEnd d b) (rightEnd d b) (b.2.val d.2.1)
    (fun k he => bipartite d hd k (b.2.property.2 _ _ he)) (connected d b)
    (marks _ b (labels d)) h2.ge (by omega)
  intro M
  obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := Auxiliary2721.fam_to_fam' hfam M
  refine ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, fun L a' b' j β hL hjj ctx => ?_⟩
  exact cyc_of_clu h2 (has_cycle d b) (H L a' b' j β hL hjj ctx)

/-- The sum of the costs over the retained quotients of one datum. -/
theorem sum_le {t : ℕ} (Cf : Job t → ℝ) (hCf : ∀ i, 0 ≤ Cf i) (c : Job t → ℝ) (U e : ℝ)
    (d : Data t) (hb : ∀ b : Index (aug d), c ⟨d, b⟩ / U ≤ Cf ⟨d, b⟩ * e) (he : 0 ≤ e) :
    (∑ b : Index (aug d), c ⟨d, b⟩) / U ≤ (∑ i, Cf i) * e := by
  let φ (b : Index (aug d)) : Job t := ⟨d, b⟩
  have hφ : Function.Injective φ := fun x y hxy => eq_of_heq (Sigma.mk.inj hxy).2
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun b _ => hb b)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ he
  rw [← Finset.sum_image (f := Cf) (fun x _ y _ he => hφ he)]
  exact Finset.sum_le_univ_sum_of_nonneg hCf

/-- The window family of the small neighbour rate on the path with s = t + 1 steps. -/
theorem fam_small {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {t : ℕ} (ht : 1 ≤ t) {Γ : ℝ}
    (hclu : ∀ (v : ℕ) (u w : Fin (t + 1) → Fin v) (r : Fin v), (∀ k, u k ≠ w k) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      ∀ a : Fin v → ℕ, 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2721.CluQ v (t + 1) u w r a Γ 1)) :
    Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2721.SmallQ (t + 1) Γ) := by
  apply Auxiliary2721.fam'_to_fam
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ :=
    Auxiliary2721.fam_uniform (CostQ t Γ) (fun jb => fam_cost hclu jb) M
  have hCs0 : 0 ≤ ∑ i, Cf i := Finset.sum_nonneg fun i _ => (hCf i).le
  have hCx0 : 0 < 2 * C₀ ^ 2 / c₀ := by positivity
  refine ⟨J, hJ, K₁, hK₁, (2 * C₀ ^ 2 / c₀) * ((∑ i, Cf i) + 1), by positivity,
    min j₀ (1 / (C₀ + 1)), ⟨lt_min hj₀ (by positivity), (min_le_left _ _).trans_lt hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  have hjj' : j < j₀ := lt_of_lt_of_le hjj (min_le_left _ _)
  have hjC : j < 1 / (C₀ + 1) := lt_of_lt_of_le hjj (min_le_right _ _)
  have hall := H L a b j β hL hjj' ctx
  obtain ⟨hab, hj, h1b, blk, small, hβa, hS, hwin⟩ := ctx
  obtain ⟨hcj, hlj, hcG, hGC, hcV, hVC, -, -, -, -, -, hb12, hb2, -⟩ := blk β hS
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := hS.1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hl : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc₀ hj) hcj
  have hl1 : flowLambda L β < 1 := by
    refine lt_of_le_of_lt hlj ((mul_lt_mul_of_pos_left hjC hC₀).trans_le ?_)
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hG : 0 < flowG L β := lt_of_lt_of_le hc₀ hcG
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hsq : 0 < Real.sqrt (flowG L β) := Real.sqrt_pos.mpr hG
  have hd := conc_dj hβ hc₀ hG hGC hcV hb2
  have hCle : (2 * C₀ ^ 2 / c₀) ≤ (2 * C₀ ^ 2 / c₀) * ((∑ i, Cf i) + 1) := by nlinarith
  have hlc : flowLambda L β ^ Auxiliary2721.cutOf L β j Γ = j ^ Γ := by
    simpa using Auxiliary2721.lam_pow_mul (Γ := Γ) 1 hl hl1 hj
  have hM : ∀ (U : Finset Site) (z : Site), ENNReal.ofReal
      (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ Auxiliary2721.cutOf L β j Γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        j ^ (-Γ) / zetaReal L β) := by
    intro U z
    rw [hlc]
    exact conc_cj hβ Γ j hj hG U z
  unfold Auxiliary2721.SmallQ
  intro lam cut G χ oddStart g root O E E' hO hE hE' hne H' hEr hadj a' f rate cap
  refine ⟨?_, fun A => conc_b L β (A O) (A E) (A E'),
    fun A z => conc_cj hβ Γ j hj hG (g.oddUnion A) z,
    hd.trans (div_le_div_of_nonneg_right hCle hsq.le)⟩
  have hEr' : E = (0 : Fin (t + 2)) ∨ E = Fin.last (t + 1) :=
    hEr.imp (fun h => h.trans (Fin.ext (by simp [root]))) id
  obtain ⟨d, hgood, hle⟩ := chain_exists hβ ht oddStart E O E' H' hEr' hO hE hE' hne hadj
    (Auxiliary2721.cutOf L β j Γ) (flowG L β ^ (3 / 2 : ℝ) * chiReal L β)
    (ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      j ^ (-Γ) / zetaReal L β)) hζ hM root
  have hb := fun b : Index (aug d) => hall ⟨d, b⟩ hgood
  have hfin : ∀ b : Index (aug d), cost L β (Auxiliary2721.cutOf L β j Γ) ⟨d, b⟩ < ⊤ :=
    fun b => (hb b).1
  have hlp0 : 0 ≤ j ^ (1 - 30 * ((t : ℝ) + 1) * Γ) := Real.rpow_nonneg hj.le _
  have hsum := sum_le Cf (fun i => (hCf i).le)
    (fun jb => (cost L β (Auxiliary2721.cutOf L β j Γ) jb).toReal) (cycleUnitT L β (t + 1))
    (j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) d (fun b => (hb b).2) hlp0
  have hY : 0 ≤ Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      j ^ (-Γ) / zetaReal L β := by positivity
  have hfin' : ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β *
      chiReal L β ^ 2 * j ^ (-Γ) / zetaReal L β) *
      ∑ b, cost L β (Auxiliary2721.cutOf L β j Γ) (t := t) ⟨d, b⟩ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun b _ => (hfin b).ne)
  have hu : exposureUnit L β g a' = cycleUnitT L β (t + 1) :=
    path_unit L β (t + 1) oddStart a' (sum_markVector [O, E'])
  refine le_trans (b := (ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (Real.sqrt (flowG L β) *
      flowG L β * chiReal L β ^ 2 * j ^ (-Γ) / zetaReal L β) *
      ∑ b, cost L β (Auxiliary2721.cutOf L β j Γ) (t := t) ⟨d, b⟩).toReal / exposureUnit L β g a') ?_ ?_
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin' hle)
      (Auxiliary164.exposureUnit_nonneg hβ g a')
  rw [hu, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal β.coe_nonneg,
    ENNReal.toReal_ofReal hY, ENNReal.toReal_sum (fun b _ => (hfin b).ne)]
  have hbY : 0 ≤ (β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      j ^ (-Γ) / zetaReal L β) := mul_nonneg β.coe_nonneg hY
  have hexp : j ^ (-Γ) * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ) =
      j ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) := by
    rw [← Real.rpow_add hj]
    congr 1
    push_cast
    ring
  have hlp : 0 ≤ j ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) := Real.rpow_nonneg hj.le _
  calc (β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        j ^ (-Γ) / zetaReal L β) *
        (∑ b : Index (aug d), (cost L β (Auxiliary2721.cutOf L β j Γ) (t := t) ⟨d, b⟩).toReal) /
        cycleUnitT L β (t + 1)
      = ((β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        j ^ (-Γ) / zetaReal L β)) *
        ((∑ b : Index (aug d), (cost L β (Auxiliary2721.cutOf L β j Γ) (t := t) ⟨d, b⟩).toReal) /
        cycleUnitT L β (t + 1)) := by ring
    _ ≤ ((β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        j ^ (-Γ) / zetaReal L β)) * ((∑ i, Cf i) * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) :=
        mul_le_mul_of_nonneg_left hsum hbY
    _ = ((β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 / zetaReal L β) *
        (∑ i, Cf i) * (j ^ (-Γ) * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) := by ring
    _ ≤ ((2 * C₀ ^ 2 / c₀) / Real.sqrt (flowG L β)) * (∑ i, Cf i) *
        (j ^ (-Γ) * j ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hCs0) ?_
        exact mul_nonneg (Real.rpow_nonneg hj.le _) (Real.rpow_nonneg hj.le _)
    _ = (2 * C₀ ^ 2 / c₀) * (∑ i, Cf i) * j ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) /
        Real.sqrt (flowG L β) := by
        rw [hexp]; ring
    _ ≤ (2 * C₀ ^ 2 / c₀) * ((∑ i, Cf i) + 1) *
        j ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) / Real.sqrt (flowG L β) := by
        refine div_le_div_of_nonneg_right ?_ hsq.le
        exact mul_le_mul_of_nonneg_right (by nlinarith) hlp

end
end Auxiliary2749

set_option linter.unusedVariables false in
/-- The three premises are written out as closed propositions. -/
theorem odd_first_path_small_neighbour_boundary_on_history_of_inputs
  (h_cluster_graph_truncation_bounds_on_history : ∀
    (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ jp, u jp ≠ w jp)
    (connected : ∀ i jp, Relation.ReflTransGen
      (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp)
    (deg : Fin v → ℕ) (hd : 2 ≤ ∑ i, deg i) (hd' : (∑ i, deg i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let cut := γ * Real.log j / Real.log lam
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, j ^ (-γ) < Z (A i)) ∨
          (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ jp, ENNReal.ofReal (Gχ * j ^ (-γ)) < mergeRate L (A (u jp)) (A (w jp))
        let event := fun odd => withCutoff L β (graph odd) deg cut
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun jp => u jp = i ∨ w jp = i).card
        let onCycle := fun jp => Relation.ReflTransGen
          (fun deg b => ∃ k, k ≠ jp ∧ ((u k = deg ∧ w k = b) ∨ (u k = b ∧ w k = deg))) (u jp) (w jp)
        let full := exposureG L β (graph (fun _ => false)) root deg
          (withCutoff L β (graph (fun _ => false)) deg cut fun _ _ _ _ => 1)
        let rawG := exposureSum L β (graph (fun _ => false)) root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) deg (fun _ _ _ _ => 1)
        let rawJo := fun odd => exposureSum L β (graph odd) root
          (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
            ∀ i ∈ (graph odd).parityClass false,
              (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
          (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) deg
          (fun _ _ _ _ => 1)
        rawG < ⊤ ∧
        exposureG L β (graph (fun _ => false)) root deg (event (fun _ => false)) ≤ C * j ^ P ∧
        (∀ odd, (∀ jp, odd (u jp) ≠ odd (w jp)) → (∀ i, degree i ≤ 2) →
          rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root deg (event odd) ≤ C * j ^ P) ∧
        ((∃ jp, onCycle jp) → full ≤ C * j ^ (1 - 30 * s * γ)) ∧
        ((∀ jp, onCycle jp) → v + 1 ≤ s → full ≤ C * j ^ (1 + 1 / 2000 - 30 * s * γ)))
  (h_scale_window_comparisons_on_history : ∀
    (W : ℝ) (hW : 0 ≤ W)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        (∀ βs : ℝ≥0, βs ≤ β →
          flowTime L β - flowTime L βs ≤ W * Real.log (1 / j) →
          let ε := C * j * Real.log (1 / j)
          let h := flowTime L β - flowTime L βs
          S βs ∧
          flowLambda L βs ≤ 2 * flowLambda L β ∧
          |flowG L βs / flowG L β - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L β * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j ∧
        lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j)
  (h_odd_first_distinct_graph_comparison : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) ∧
      ((g.odd root = true ∨ Inv F) →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint))
    
    (s : ℕ) (hs : 2 ≤ s) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((s : ℝ) + 1)))
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let lam := flowLambda L β
        let cut := Γ * Real.log j / Real.log lam
        let G := flowG L β
        let χ := chiReal L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path s oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ s⟩
        ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
        ∀ H : Fin g.n, (E = root ∨ E = Fin.last s) →
          (∃ e, g.ends e = (E, H) ∨ g.ends e = (H, E)) →
        let a := markVector [O, E']
        let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
        let rate := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) => (mergeRate L (A H) (A E)).toReal
        let cap := G ^ (3 / 2 : ℝ) * χ
        exposureJo L β g root a (withCutoff L β g a cut fun _ A _ _ =>
          if rate A ≤ cap then f A else 0) ≤
            C * j ^ (1 - (30 * (s : ℝ) + 1) * Γ) / Real.sqrt G ∧
        (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)),
          f A ≤ ENNReal.ofReal ((β : ℝ) * ∑ z ∈ A E' ∩ A E, attachWeight L (A O) z)) ∧
        (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ),
          ENNReal.ofReal cap *
            percolationMeasure L β
              {ω | ENNReal.ofReal (j ^ Γ * zetaReal L β) ≤
                ((clusterOff (g.oddUnion A) ω z).encard : ℝ≥0∞)} ≤
              ENNReal.ofReal (Real.sqrt G * G * χ ^ 2 * j ^ (-Γ) / zetaReal L β)) ∧
        (β : ℝ) * Real.sqrt G * G * χ ^ 2 / zetaReal L β ≤ C / Real.sqrt G := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht : 1 ≤ t := by omega
  have hclu : ∀ (v : ℕ) (u w : Fin (t + 1) → Fin v) (r : Fin v), (∀ k, u k ≠ w k) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      ∀ a : Fin v → ℕ, 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2721.CluQ v (t + 1) u w r a Γ 1) :=
    fun v u w r hl hconn a h1 h2 => h_cluster_graph_truncation_bounds_on_history v (t + 1)
      (Nat.succ_pos _) u w r hl hconn a h1 h2 Γ 1 hΓ one_pos K₀ c₀ C₀ hK₀ hc₀ hC₀
      Cmom Cpair Csmall Cpiv
  exact Auxiliary2749.fam_small hc₀ hC₀ ht hclu

end Z6
