module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder

public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
public import Z6.Proofs.ScalarTwoMarkCycleDescentAux
public import Z6.Proofs.ScalarThreeMarkCycleDescentAux
public import Z6.Proofs.CycleGeneratorChordBoundAux

public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux
public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux2
public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux3
import all Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux3

/-! # Fixed-rank scalar cycles from history estimates -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary2654
open Auxiliary410 (val₂)
open Auxiliary411 (val₃ aim)
noncomputable section

variable {L R r : ℕ}

structure Local (L : ℕ) (β : ℝ≥0) (j M c₀ C₀ : ℝ) (Cmom Cpiv : ℕ → ℝ) (J : ℕ) : Prop where
  moments : Moments L β M Cmom Cpiv J
  lam : c₀ * j ≤ flowLambda L β
  lower : c₀ ≤ flowG L β
  rates : |gRate L β| + |vRate L β| + |timeDeriv L (flowLambda L) β / flowLambda L β| ≤ C₀ * j
  eta : eta1 L β + eta2 L β ≤ ENNReal.ofReal (C₀ * j)
  loss : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j
  pair : Auxiliary367.pairs L β (fun A B =>
      Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ))

private theorem initial (R : ℕ) (M c₀ : ℝ) (hc : 0 < c₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ ε > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → 4*R+2 ≤ N →
    0 < j → j < ε → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β →
    ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
    (∀ i : Fin r, i ≠ 0 → |normalizedCycleSum L β r (markVector [0,i])| ≤ j ^ (-(2:ℝ))) ∧
    (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L β r (markVector (List.ofFn m))| ≤ j ^ (-(2:ℝ))) := by
  induction R with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro L β N j H hN hj hj' hg hl l inst h2 hr
    omega
  | succ R ih =>
    obtain ⟨ε,hε,Hε⟩ := ih
    by_cases hR : 2 ≤ R+1
    · obtain ⟨D,hD,HD⟩ := crude _ hR M c₀ hc Cmom Cpiv
      refine ⟨min ε D⁻¹, by positivity, ?_⟩
      intro L β N j H hN hj hj' hg hl l inst h2 hr
      rcases Nat.lt_or_eq_of_le hr with h | h
      · exact Hε H (by omega) hj (lt_min_iff.mp hj').1 hg hl _ h2 (by omega)
      subst l
      have hp : D / j ≤ j ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg hj.le, Real.rpow_two]
        have he : D * j ≤ 1 := by
          have h := mul_le_mul_of_nonneg_left (lt_min_iff.mp hj').2.le hD.le
          rwa [mul_inv_cancel₀ hD.ne'] at h
        field_simp
        linarith
      obtain ⟨h₁,h₂⟩ := HD H hN hj hg hl
      exact ⟨fun i hi => (h₁ i hi).trans hp, fun m hm => (h₂ m hm).trans hp⟩
    · refine ⟨1,zero_lt_one,?_⟩
      intro L β N j H hN hj hj' hg hl l inst h2 hr
      omega

abbrev exponent (q : ℝ) := min q (Auxiliary367.kappa / 16)

theorem exponent_pos {q : ℝ} (hq : 0 < q) : 0 < exponent q :=
  lt_min hq (by norm_num [Auxiliary367.kappa])

/-- Reduction to the untested even-rank boundary comparison, with all constants chosen before L, the
history and j. -/
theorem reduction (r : ℕ) [NeZero r] (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R)
    (hev : Even R) (c₀ C₀ : ℝ) (hc : 0 < c₀) (hC : 0 < C₀) (Cmom Cpiv : ℕ → ℝ)
    (q : ℝ) (hq : 0 < q) (M K U : ℝ) (hK : 0 ≤ K) (hU : 0 < U) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0:ℝ), ∃ C > (0:ℝ), ∃ j₀ ∈ Ioo (0:ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), 0 < j → j < j₀ →
    let S := fun β : ℝ≥0 => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Icc a b
    (∀ β : ℝ≥0, S β → Local L β j M c₀ C₀ Cmom Cpiv J) →
    (∀ β : ℝ≥0, S β → a + K * Real.log (1/j) ≤ flowTime L β → Boundary R L β (U * j ^ q)) →
    ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
    ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
    (∀ i : Fin r, i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |val₂ L i β - cycleConst r| + |val₃ L m β - aim m| ≤ C * j ^ exponent q) ∧
    (2700 ≤ r → Even r → |val₂ L (0 : Fin r) β - (cycleConst (r - 1) + 2 * cycleConst r)| ≤
      C * j ^ exponent q) := by
  obtain ⟨N,D,hD,hs⟩ := seeds R M c₀ C₀ hc hC Cmom Cpiv
  obtain ⟨ε,hε,hinit⟩ := initial R M c₀ hc Cmom Cpiv
  let A := ((R:ℝ)+2) * C₀
  have hA : 0 < A := by unfold A; positivity
  let F := 4 + A + cost R * D + (U+U)
  have hcost : 0 < cost R := by unfold cost; positivity
  have hF : 4 ≤ F ∧ A ≤ F ∧ cost R * D ≤ F ∧ U+U ≤ F := by
    unfold F
    have h := mul_pos hcost hD
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  have hf : 0 < F := by linarith [hF.1]
  have hh := exponent_pos hq
  have hgain : 0 < gain R r := by unfold gain; positivity
  refine ⟨max N (4*R+2), by omega, K + 2 * (2 + exponent q), by positivity,
    17 * gain R r * F, by positivity, min ε (min (1/2) ((1/8)/A)),
    ⟨by positivity,(min_le_of_right_le (min_le_left _ _)).trans_lt (by norm_num)⟩, ?_⟩
  intro L hL a b j hj hj' S H HB βa ha htime β hb hlate
  obtain ⟨hjε,hhalf,hjA⟩ := (show j < ε ∧ j < 1/2 ∧ j < (1/8)/A by
    simpa only [lt_min_iff] using hj')
  have hj1 : j ≤ 1 := by linarith
  have hpos : 0 < (βa:ℝ) := by linarith only [(H βa ha).moments.half]
  refine after_wait hL hr hR hev hj hj1 hK hF.1 ha.1 hpos htime hb.1 hb.2 ?_ ?_ hlate hh
  · intro z hz hzt hzt'
    have p := H z ⟨hz,hzt⟩
    have hq' : exponent q ≤ 1 := (min_le_right ..).trans (by norm_num [Auxiliary367.kappa])
    have scale {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : exponent q ≤ t) :
        x * j ^ t ≤ y * j ^ exponent q :=
      mul_le_mul hxy (Real.rpow_le_rpow_of_exponent_ge hj hj1 ht) (by positivity) (hx.trans hxy)
    refine ⟨(mul_pos hc hj).trans_le p.lam, ?_, ?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left p.rates (by positivity : (0:ℝ) ≤ R+2)
      rw [← mul_assoc] at hm
      refine hm.trans (le_min ?_ ?_)
      · simpa only [Real.rpow_one] using scale hA.le hF.2.1 hq'
      · exact (mul_comm A j).le.trans ((lt_div_iff₀ hA).mp hjA).le
    · intro l inst hl hlR
      rw [Real.toNNReal_coe]
      refine hs p.moments (le_max_left ..) hj hj1 p.lower p.lam p.eta p.loss p.pair l hl hlR.le _ ?_
      rw [le_div_iff₀ hcost, mul_comm _ (cost R), ← mul_assoc]
      exact scale (mul_pos hcost hD).le hF.2.2.1 (min_le_right ..)
    · exact Boundary.top (HB z ⟨hz,hzt⟩ hzt') hz (by
        rw [← add_mul]
        exact scale (by positivity) hF.2.2.2 (min_le_left ..))
  · intro z hz hzt
    have p := H z ⟨hz,hzt⟩
    exact hinit p.moments (le_max_right ..) hj hjε p.lower p.lam

end
end Auxiliary2654
end Z6
