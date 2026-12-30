module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Rerooting
import Z6.Foundations.TreeGraph

/-!
# Initial scalar limits at the entry intensity

The conditional theorem assembles the initial bounds, spatial scale, volume drift and the
exploration score into the four limits.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary521

/-- `j → 0` from the right. -/
theorem tendsto_entryJ : Tendsto entryJ atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun L : ℕ => ((rangeCount L : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono two_mul_le_rangeCount
          (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
    exact tendsto_inv_atTop_zero.comp h
  · filter_upwards [eventually_ge_atTop 1] with L hL using entryJ_pos hL

theorem entryJ_lt_one {L : ℕ} (hL : 1 ≤ L) : entryJ L < 1 := by
  have h := two_mul_le_rangeCount L
  have h2 : (2 : ℝ) ≤ rangeCount L := by exact_mod_cast (by omega : 2 ≤ rangeCount L)
  unfold entryJ
  rw [inv_lt_one₀ (by linarith)]
  linarith

theorem tendsto_entryJ_rpow : Tendsto (fun L => entryJ L ^ (1 / 100 : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (1 / 100 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 100)).tendsto 0
    simpa [Real.zero_rpow (by norm_num : (1 / 100 : ℝ) ≠ 0)] using this
  exact h.comp (tendsto_entryJ.mono_right nhdsWithin_le_nhds)

/-- `j (1 + c + log (1/j))^k → 0`, for `k = 1, 2`. -/
theorem tendsto_j_log (c : ℝ) :
    Tendsto (fun L => entryJ L * (1 + c + Real.log (entryJ L)⁻¹)) atTop (𝓝 0) ∧
    Tendsto (fun L => entryJ L * (1 + c + Real.log (entryJ L)⁻¹) ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hj := tendsto_entryJ
  have hr : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      this.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun L => entryJ L ^ (1 / 2 : ℝ) * (1 + c + Real.log (entryJ L)⁻¹))
      atTop (𝓝 0) := by
    have h1 := (hr.comp hj).mul_const (1 + c)
    have h2 := (hlog.comp hj).neg
    have := (h1.add h2)
    simp only [zero_mul, neg_zero, add_zero] at this
    refine this.congr fun L => ?_
    simp only [Function.comp, Real.log_inv]
    ring
  have hjr : Tendsto (fun L => entryJ L ^ (1 / 2 : ℝ)) atTop (𝓝 0) := hr.comp hj
  have hsq : ∀ L : ℕ, 1 ≤ L → entryJ L = entryJ L ^ (1 / 2 : ℝ) * entryJ L ^ (1 / 2 : ℝ) := by
    intro L hL
    rw [← Real.rpow_add (entryJ_pos hL)]
    norm_num
  constructor
  · have := hjr.mul hw
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [← mul_assoc, ← hsq L hL]
  · have := hw.pow 2
    rw [zero_pow (by norm_num)] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [mul_pow, sq (entryJ L ^ (1 / 2 : ℝ)), ← hsq L hL]

theorem entryQJ_pos {L : ℕ} (hL : 1 ≤ L) : 0 < entryQJ L := by
  rw [entryQJ_eq]
  have := entryJ_pos hL
  have : 0 < L := hL
  positivity

/-- The universal bound `V ≤ 1` from the tree-graph bound for the second volume moment. -/
theorem flowV_le_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    flowV L β ≤ 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hχ₂ := pow_pos hχ 2
  have htree := volumeMoment_le_tree L β (k := 2) (by decide)
  change volumeMoment L β 2 ≤ (1 : ℕ) * susceptibility L β ^ 3 at htree
  simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
  have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne) htree
  rw [volumeSecondMoment_toReal_eq hβ, ENNReal.toReal_pow, ← chiReal_coe] at hm
  apply (div_le_one hχ₂).2
  apply le_of_mul_le_mul_left (a := chiReal L β) _ hχ
  simpa only [pow_succ, mul_comm] using hm

end Auxiliary521

theorem entry_walk_initial_scalar_limits_of_inputs
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_entry_initial_spatial_scale :
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let t := flowTime L β
          let χ := chiReal L β
          let q := entryQJ L
          (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowG L β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowS L) (Set.Ici 0) β ∧
          |timeDeriv L (flowS L) β - q / (flowG L β * χ)| ≤ C * entryJ L * q * (1 + t) ∧
          |flowS L β - q * β| ≤ C * entryJ L * q * (1 + t) ^ 2 ∧
          (1 / 2 ≤ (β : ℝ) →
            0 < flowS L β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            |uRate L β| ≤ C * (χ⁻¹ + entryJ L * (1 + t))))
    (h_entry_initial_volume_drift :
      let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let majorant (L : ℕ) :=
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L (βe L)
        let τ2 := τ ⋆ᵣ₊ τ
        (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L (βe L)
      (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
        (βe L : ℝ≥0∞) < criticalIntensity L ∧ majorant L < ⊤ ∧
        0 < flowV L (βe L) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
        |vRate L (βe L)| ≤ C * (majorant L).toReal) ∧
      Tendsto (fun L : ℕ => (majorant L).toReal) atTop (𝓝 0))
    (h_exploration_score : ∀ (L : ℕ) (_ : 1 ≤ L),
      (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
          (Y : List (Bond × Bool) → ℝ),
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω, next (run ω N) = none) →
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∃ C, ∀ T, |Y T| ≤ C) →
        ∀ β : ℝ, 0 < β →
          HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
            (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
          ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
          ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
            β⁻¹ ^ 2 *
              ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β) :
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      (βe L : ℝ≥0∞) < criticalIntensity L ∧ 0 < entryQJ L ∧
      0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0) := by
  intro βe
  obtain ⟨C1, hC1, hb⟩ := h_entry_walk_initial_bounds
  obtain ⟨C2, hC2, hs⟩ := h_entry_initial_spatial_scale
  obtain ⟨⟨C3, hC3, hd⟩, hmaj⟩ := h_entry_initial_volume_drift
  have ha : ∀ L : ℕ, 1 ≤ L → 0 < entryJ L ^ (1 / 100 : ℝ) ∧ entryJ L ^ (1 / 100 : ℝ) < 1 :=
    fun L hL => ⟨Real.rpow_pos_of_pos (entryJ_pos hL) _,
      Real.rpow_lt_one (entryJ_pos hL).le (Auxiliary521.entryJ_lt_one hL) (by norm_num)⟩
  have hβ : ∀ L : ℕ, 1 ≤ L → (βe L : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) :=
    fun L hL => Real.coe_toNNReal _ (by linarith [(ha L hL).2])
  have hβpos : ∀ L : ℕ, 1 ≤ L → 0 < βe L := fun L hL => by
    rw [← NNReal.coe_pos, hβ L hL]; linarith [(ha L hL).2]
  have hlogα : ∀ L : ℕ, 1 ≤ L →
      Real.log ((1 - (βe L : ℝ))⁻¹) = Real.log (entryJ L)⁻¹ / 100 := fun L hL => by
    rw [hβ L hL, sub_sub_cancel, Real.log_inv, Real.log_rpow (entryJ_pos hL), Real.log_inv]
    ring
  have hcr : ∀ L : ℕ, 1 ≤ L → ENNReal.ofReal (βe L : ℝ) < criticalIntensity L := fun L hL => by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (hb L hL (βe L) le_rfl).1
  have hlogpos : ∀ L : ℕ, 1 ≤ L → 0 ≤ Real.log (entryJ L)⁻¹ := fun L hL =>
    Real.log_nonneg (one_le_inv_iff₀.2 ⟨entryJ_pos hL, (Auxiliary521.entryJ_lt_one hL).le⟩)
  set c := |Real.log C1| with hc
  obtain ⟨hw1, hw2⟩ := Auxiliary521.tendsto_j_log c
  have hα0 := Auxiliary521.tendsto_entryJ_rpow
  have hβ1 : Tendsto (fun L => (βe L : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun L => 1 - entryJ L ^ (1 / 100 : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hα0
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL using (hβ L hL).symm
  -- time bound
  have ht : ∀ L : ℕ, 1 ≤ L → 0 ≤ flowTime L (βe L) ∧
      flowTime L (βe L) ≤ c + Real.log (entryJ L)⁻¹ := fun L hL => by
    refine ⟨flowTime_nonneg (hcr L hL), ?_⟩
    obtain ⟨-, -, -, -, -, -, hχ, -⟩ := hb L hL (βe L) le_rfl
    have hχpos := chiReal_pos (hcr L hL)
    have hpos : 0 < (1 - (βe L : ℝ))⁻¹ := by rw [hβ L hL, sub_sub_cancel]; exact inv_pos.2 (ha L hL).1
    unfold flowTime
    calc Real.log (chiReal L (βe L)) ≤ Real.log (C1 * (1 - (βe L : ℝ))⁻¹) :=
          Real.log_le_log hχpos hχ
      _ = Real.log C1 + Real.log ((1 - (βe L : ℝ))⁻¹) := Real.log_mul (by linarith) hpos.ne'
      _ ≤ c + Real.log (entryJ L)⁻¹ := by
          rw [hlogα L hL]
          have := le_abs_self (Real.log C1)
          have := hlogpos L hL
          linarith
  have hc0 : 0 ≤ c := abs_nonneg _
  have hj0 := fun L : ℕ => fun hL : 1 ≤ L => (entryJ_pos hL).le
  -- G → 1
  have hG1 : ∀ L : ℕ, 1 ≤ L → flowG L (βe L) ≤ 1 := fun L hL => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hb L hL (βe L) le_rfl
    linarith
  have hG : Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ => 1 - flowG L (βe L)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hw1.const_mul C1)
      · filter_upwards [eventually_ge_atTop 1] with L hL
        linarith [hG1 L hL]
      · filter_upwards [eventually_ge_atTop 1] with L hL
        obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, -⟩ := hb L hL (βe L) le_rfl
        have hl := hlogpos L hL
        have hj := entryJ_pos hL
        rw [hlogα L hL] at h2
        have hnn : 0 ≤ C1 * entryJ L * (1 + Real.log (entryJ L)⁻¹ / 100) := by positivity
        have h3 := ENNReal.toReal_le_of_le_ofReal hnn
          ((le_iSup _ 0).trans h2)
        have h4 : (C1 * entryJ L * (1 + Real.log (entryJ L)⁻¹ / 100)) ≤
            C1 * (entryJ L * (1 + c + Real.log (entryJ L)⁻¹)) := by
          have : C1 * entryJ L * (c + Real.log (entryJ L)⁻¹ * (99 / 100)) ≥ 0 := by positivity
          nlinarith
        linarith
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hGpos : ∀ L : ℕ, 1 ≤ L → 0 < flowG L (βe L) := fun L hL =>
    (hs L hL (βe L) le_rfl).2.1
  -- V → 1
  have hV : Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun L : ℕ => (βe L : ℝ) ^ 2 * flowG L (βe L) ^ 2) atTop (𝓝 1) := by
      simpa using (hβ1.pow 2).mul (hG.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hB := (h_exploration_score L hL).2 (βe L) (hb L hL (βe L) le_rfl).1
      have hGp := hGpos L hL
      have h1 : (βe L : ℝ) * flowG L (βe L) ≤ Real.sqrt (flowV L (βe L)) := by
        have := (le_div_iff₀ hGp).1 hB
        exact this
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [Real.sq_sqrt (flowV_pos (hcr L hL)).le] at h2
      calc (βe L : ℝ) ^ 2 * flowG L (βe L) ^ 2 = ((βe L : ℝ) * flowG L (βe L)) ^ 2 := by ring
        _ ≤ _ := h2
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact Auxiliary521.flowV_le_one (hb L hL (βe L) le_rfl).1
  have hq := fun L : ℕ => fun hL : 1 ≤ L => Auxiliary521.entryQJ_pos hL
  -- S / q → 1
  have hS : Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L - βe L) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hw2.const_mul C2)
      filter_upwards [eventually_ge_atTop 1] with L hL
      obtain ⟨-, -, -, -, -, h, -⟩ := hs L hL (βe L) le_rfl
      have hqq := hq L hL
      have ht' := ht L hL
      have hj := entryJ_pos hL
      rw [Real.norm_eq_abs, show flowS L (βe L) / entryQJ L - βe L =
        (flowS L (βe L) - entryQJ L * βe L) / entryQJ L by field_simp, abs_div,
        abs_of_pos hqq, div_le_iff₀ hqq]
      refine h.trans ?_
      have h1 : (1 + flowTime L (βe L)) ^ 2 ≤ (1 + c + Real.log (entryJ L)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have : 0 ≤ C2 * entryJ L * entryQJ L := by positivity
      calc C2 * entryJ L * entryQJ L * (1 + flowTime L (βe L)) ^ 2
          ≤ C2 * entryJ L * entryQJ L * (1 + c + Real.log (entryJ L)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 this
        _ = _ := by ring
    simpa using h0.add hβ1
  -- v and u
  have hvu : Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0) := by
    have hv : Tendsto (fun L : ℕ => |vRate L (βe L)|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
        (by simpa only [mul_zero] using hmaj.const_mul C3)
      filter_upwards [eventually_ge_atTop 1] with L hL
      exact (hd L hL).2.2.2.2.2
    have hu : Tendsto (fun L : ℕ => |uRate L (βe L)|) atTop (𝓝 0) := by
      have hχ0 : Tendsto (fun L : ℕ => entryJ L ^ (1 / 100 : ℝ) + C1 * entryJ L) atTop (𝓝 0) := by
        have := hα0.add ((Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).const_mul C1)
        simpa only [mul_zero, add_zero] using this
      have hb2 : Tendsto (fun L : ℕ => C2 * ((entryJ L ^ (1 / 100 : ℝ) + C1 * entryJ L) +
          entryJ L * (1 + c + Real.log (entryJ L)⁻¹))) atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using (hχ0.add hw1).const_mul C2
      have hev : ∀ᶠ L : ℕ in atTop, 1 / 2 ≤ (βe L : ℝ) :=
        hβ1.eventually (eventually_ge_nhds (by norm_num))
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb2
      filter_upwards [eventually_ge_atTop 1, hev] with L hL hh
      obtain ⟨-, -, -, -, -, -, h⟩ := hs L hL (βe L) le_rfl
      have hu' := (h hh).2.2
      obtain ⟨-, -, -, h1, h2, -⟩ := hb L hL (βe L) le_rfl
      have ht' := ht L hL
      have hj := entryJ_pos hL
      have hχ' : (chiReal L (βe L))⁻¹ ≤ entryJ L ^ (1 / 100 : ℝ) + C1 * entryJ L := by
        have := hβ L hL
        linarith
      refine hu'.trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
      have : entryJ L * (1 + flowTime L (βe L)) ≤ entryJ L * (1 + c + Real.log (entryJ L)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) hj.le
      linarith
    simpa using hv.add hu
  refine ⟨fun L hL => ?_, hG, hV, hS, hvu⟩
  obtain ⟨hcrL, -, hdT, hdV, hdLV, -⟩ := hd L hL
  obtain ⟨-, -, hdT', hdS, -⟩ := hs L hL (βe L) le_rfl
  have hSp : 0 < flowS L (βe L) := by
    have := flowS_pos hL (by exact_mod_cast hβpos L hL) (hcr L hL)
    exact this
  refine ⟨(hb L hL (βe L) le_rfl).1, hq L hL, hGpos L hL, flowV_pos (hcr L hL), hSp, hdT', hdLV, ?_⟩
  exact hdS.log hSp.ne'

end Z6
