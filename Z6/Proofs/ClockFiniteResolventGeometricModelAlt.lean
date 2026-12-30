module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.ClockFiniteResolventGeometricModel
import Z6.Proofs.ClockRadialProfilePushforwardIntegral

/-!
# Finite coefficient calculation for the clock resolvent

clk:finite-coefficients
-/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary718 in
set_option linter.unusedVariables false in
theorem clock_finite_resolvent_geometric_model_of_inputs_v2
    (h_clock_terminal_coefficient_cycle_transfer :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
      (hq : IsClockCutOrder q) (Ce : ℝ) (B : ℝ) (hB : 0 ≤ B)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
          ∃ c > (0 : ℝ),
          ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
          ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
            (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
            (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
              rowSplitConst rowEnvelopeConst : ℝ),
          (∀ (first cuts : ℕ), q ≤ cuts → cuts ≤ q + 1 →
            ∃ p : ℕ, (p = first + 3 ∨ p = first + 4) ∧ Odd p ∧
              first + 3 ≤ p ∧ p + 3 ≤ first + cuts) ∧
          (∀ (p p' last first' : ℕ), p + 3 ≤ last → last ≤ first' → first' + 3 ≤ p' →
            p + 6 ≤ p') ∧
          ∀ profileOrder : ℕ, 1 ≤ profileOrder →
            ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryStanding L δ (max 2 M_B) c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            EntryStrictVariance Ce L →
            EntryPositiveLosses L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              ∀ t : ℕ, t ≤ 8 * (q + 2) ^ 3 →
              ∀ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) →
              let g (j : Fin t) := ContactGraph.cycle (k j)
              ∀ (root : (j : Fin t) → Fin (g j).n), (∀ j, (root j).val = 0) →
              ∀ (a : (j : Fin t) → Fin (g j).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
                (∀ j, a j (root j) = 2) → (∀ j, (∑ l, a j l) ≤ 4) →
              ∀ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (g j).n),
                (∀ j, 1 ≤ d j ∧ d j ≤ 3) →
                (∀ j i, (g j).odd (pos j i) = true ∧ a j (pos j i) = 0) →
                (∀ j i e l, (g j).ends e = (pos j i, l) ∨ (g j).ends e = (l, pos j i) → a j l = 0) →
                (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) →
              let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
              ∀ P : Fin t → Polynomial ℂ, (∀ j z, z ∈ D → ‖(P j).eval z‖ ≤ B) →
              let n := clockScale L β
              let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
                  (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
                pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
              let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
                  (ℓ : Fin (g j).m → Site × Site) :=
                ∏ i, clockTest n z (N j η ℓ i)
              let closedMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
                exposureSum L β (g j) (root j)
                  (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
                  (fun cfg _ _ => cfg none) (a j) test
              let openMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
                open Classical in
                let interior := {e : Fin (g j).m // 0 < e.val ∧ e.val + 1 < (g j).m}
                ∫⁻ cfg, ∑' A : Fin (g j).n → Finset Site,
                  if (0 : Site) ∈ A (root j) ∧ Function.Injective A then
                    ∑' ℓ : Fin (g j).m → Site × Site,
                      ∑' v : (i : Fin (g j).n) → Fin (a j i) → Site,
                        ∑' R : interior ↪ Bond,
                          let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                          if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                              (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                                (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                              (∀ e, (ℓ e).1 ∈ A ((g j).ends e).1 ∧ (ℓ e).2 ∈ A ((g j).ends e).2) ∧
                              (∀ l s, v l s ∈ A l) then
                            (∏ e : Fin (g j).m, if 0 < e.val ∧ e.val + 1 < (g j).m then 1 else
                              ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                              test (fun _ => closed) A ℓ v / ((A (root j)).card : ℝ≥0∞)
                          else 0
                  else 0 ∂percolationMeasure L β
              let genuine (j : Fin t) (z : ℂ) :=
                let part (p : ℂ → ℝ) :=
                  exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
                Complex.mk (part Complex.re - part (fun u => -u.re))
                  (part Complex.im - part (fun u => -u.im))
              let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
                let r := profilePsi w
                let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
                ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
              let E (j : Fin t) (z : ℂ) := genuine j z - ∫ w, density j z w ∂omegaMeasure
              let error (z : ℂ) := ∑ j, (P j).eval z * E j z
              1 ≤ n ∧
              (∀ j, closedMass j (fun _ _ _ _ => 1) < ⊤) ∧
              (∀ j (z : ℝ), z ∈ Set.Icc 0 (1 / 2) →
                let test : LabelledTest (g j) (a j) := fun η _ ℓ _ =>
                  ENNReal.ofReal (F j (z : ℂ) η ℓ).re
                closedMass j test < ⊤ ∧ openMass j test < ⊤ ∧
                closedMass j test =
                  ENNReal.ofReal (switchingFactor L β ^ (2 * k j - 2)) * openMass j test) ∧
              (∀ j z, z ∈ D → Integrable (density j z) omegaMeasure) ∧
              (∀ j, AnalyticOnNhd ℂ (E j) D ∧ (∀ z ∈ D, ‖E j z‖ ≤ C) ∧
                ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
                  Integrable (density j (z : ℂ)) omegaMeasure ∧
                  ‖E j (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
              AnalyticOnNhd ℂ error D ∧ (∀ z ∈ D, ‖error z‖ ≤ C) ∧
              (∀ z ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
              ∀ m ≥ 3 * q + 10,
                ‖clockFilter m error‖ ≤ C * 8 ^ m * flowLambda L β ^ (c / 2))
    (h_clock_filtered_radial_inverse_power_bound :
      ∀ (j : ℕ),
          ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
            let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
            Integrable f clockRadialMeasure ∧
            (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (h_clock_radial_profile_pushforward_integral :
      ∀ (𝕜 : Type*) (_ : RCLike 𝕜) (Φ : ℝ → 𝕜)
          (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
          Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
          (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
            ∫ r, Φ r ∂clockRadialMeasure)
    (q : ℕ) (hq : IsClockCutOrder q) (m : ℕ) (hm : 3 * q + 10 ≤ m)
    (n : ℝ) (hn : 1 ≤ n) :
    (∀ (r : ℝ) (z : ℝ), 1 + z * r ≠ 0 →
      let A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r
      let u := -MvPowerSeries.C r * clockShiftSeries n z * A
      let R := (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)⁻¹
      (∀ (l i : ℕ), i ≤ 2 →
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i) (A ^ (l + 1)) =
          ∑ a ∈ (Finset.univ.filter fun a : Fin (l + 1) → Fin 3 => (∑ k, (a k).val) = i),
            ∏ k, clockMarkWeight (a k) r / ((a k).val.factorial : ℝ)) ∧
      (∀ l : ℕ,
        MvPowerSeries.truncTotal 3 (∑ k ∈ Finset.range l, u ^ k * A) +
          MvPowerSeries.truncTotal 3 (u ^ l * R) = clockFiniteResolvent n z r) ∧
      (∀ (z' : ℝ) (N : ℕ), clockTest n z N * Real.exp (z' * (N : ℝ) / n) =
        clockTest n (n * (1 - (1 - z / n) * Real.exp (z' / n))) N) ∧
      (∀ N : ℕ,
        let σ := MvPowerSeries.X (R := ℝ) (1 : Fin 2)
        MvPowerSeries.truncTotal 3
          ((MvPowerSeries.C (1 - z / n) *
              (1 + MvPowerSeries.C n⁻¹ * σ + MvPowerSeries.C (1 / (2 * n ^ 2)) * σ ^ 2)) ^ N) =
          MvPowerSeries.truncTotal 3
            ((1 - MvPowerSeries.C n⁻¹ * clockShiftSeries n z) ^ N))) ∧
    ∀ i j : ℕ, i + j ≤ 2 →
      let a := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
      let coefficient (r z : ℝ) := (clockFiniteResolvent n z r).coeff a
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coefficient r) (1 / 4)) ∧
      Integrable (fun w => let r := profilePsi w
        r ^ 2 * clockMarkWeight 2 r * clockFilter m (coefficient r)) omegaMeasure := by
  have hn0 : n ≠ 0 := by positivity
  refine ⟨fun r z hz => ?_, fun i j hij => ?_⟩
  · intro A u R
    have hA : MvPowerSeries.constantCoeff A ≠ 0 := by
      simp [A, markingSeries_eq]
    have hB : MvPowerSeries.constantCoeff (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z) ≠ 0 :=
      isUnit_iff_ne_zero.mp
        (MvPowerSeries.isUnit_iff_constantCoeff.mp (clockFiniteResolvent_isUnit (𝕜 := ℝ) n z r hz))
    refine ⟨fun l i _ => coeff_marking_pow r l i, fun l => ?_,
      fun z' N => clockTest_identity n z z' hn0 N, fun N => ?_⟩
    · rw [← map_add, geom_model A (clockShiftSeries n z) r hA hB l]
      rfl
    · simp only []
      rw [shift_identity]
  · intro a coefficient
    have hm1 : 1 ≤ m := by omega
    refine ⟨fun r hr => ?_, ?_⟩
    · have hmem : ((r, (1 / 4 : ℝ)) : ℝ × ℝ) ∈ box := by
        refine ⟨?_, ?_⟩
        · show |r| < 2
          rw [abs_of_nonneg hr.1]; linarith [hr.2]
        · show |(1 / 4 : ℝ)| < 1 / 2
          rw [abs_of_pos (by norm_num)]; norm_num
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (clockFiniteResolvent n p.2 p.1 :
          MvPolynomial (Fin 2) ℝ).coeff a) (r, 1 / 4) :=
        (cd_resolvent n a).contDiffAt (isOpen_box.mem_nhds hmem)
      have h2 := h1.comp (1 / 4 : ℝ)
        (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ => ((r, z) : ℝ × ℝ)) (1 / 4))
      exact h2.of_le (by exact_mod_cast le_top)
    · obtain ⟨g, hgc, hge, K, hK⟩ := filtered_coeff n a m hm1
      set c : ℝ := (-1 / 4 : ℝ) ^ m / (m.factorial : ℝ) with hc
      let f : ℝ → ℝ := fun r => (r ^ 4)⁻¹ * (r ^ 2 * (r + 2 * r ^ 2) * (c * g r))
      let Φ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 2) f
      have hfc : ContinuousOn f (Set.Ioo 0 2) := by
        have hgc' : ContinuousOn g (Set.Ioo 0 2) :=
          hgc.continuousOn.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
        refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) ?_
        · have := hx.1; positivity
        · exact (by fun_prop : Continuous fun r : ℝ => r ^ 2 * (r + 2 * r ^ 2)).continuousOn.mul
            (continuousOn_const.mul hgc')
      have hΦm : Measurable Φ := by
        have := ContinuousOn.measurable_piecewise (s := Set.Ioo (0 : ℝ) 2) (f := f)
          (g := fun _ => 0) hfc continuousOn_const measurableSet_Ioo
        have e : Φ = (Set.Ioo (0 : ℝ) 2).piecewise f (fun _ => 0) := by
          funext x; simp only [Φ, Set.indicator, Set.piecewise]; congr
        rw [e]; exact this
      have hΦi : Integrable Φ clockRadialMeasure := by
        refine Integrable.of_bound hΦm.aestronglyMeasurable (3 * |c| * |K|) ?_
        filter_upwards [radial_ae_mem] with r hr
        have hr2 : r ∈ Set.Ioo (0 : ℝ) 2 := ⟨hr.1, by linarith [hr.2]⟩
        have hgr := hK r ⟨hr.1.le, hr.2.le⟩
        have hr0 := hr.1
        simp only [Φ, Set.indicator_of_mem hr2, f, Real.norm_eq_abs]
        have e : (r ^ 4)⁻¹ * (r ^ 2 * (r + 2 * r ^ 2) * (c * g r)) =
            (1 + 2 * r) * c * (g r / r) := by field_simp
        rw [e, abs_mul, abs_mul, abs_div (g r) r, abs_of_pos hr0]
        have h1 : |g r| / r ≤ |K| := by
          rw [div_le_iff₀ hr0]
          calc |g r| ≤ K * r := hgr
            _ ≤ |K| * r := mul_le_mul_of_nonneg_right (le_abs_self K) hr0.le
        have h2 : |1 + 2 * r| ≤ 3 := by
          rw [abs_of_pos (by linarith)]; linarith [hr.2]
        calc |1 + 2 * r| * |c| * (|g r| / r) ≤ 3 * |c| * |K| := by
              gcongr
          _ = 3 * |c| * |K| := rfl
      obtain ⟨hInt, -⟩ := clock_radial_profile_pushforward_integral Φ hΦm hΦi
      refine hInt.congr (ae_of_all _ fun w => ?_)
      have hp0 := psi_pos w
      have hp1 := psi_le_one w
      have hp2 : profilePsi w ∈ Set.Ioo (0 : ℝ) 2 := ⟨hp0, by linarith⟩
      have hfil : clockFilter m (fun z => (clockFiniteResolvent n z (profilePsi w) :
          MvPolynomial (Fin 2) ℝ).coeff a) = c * g (profilePsi w) := by
        unfold clockFilter
        rw [hge _ (by rw [abs_of_pos hp0]; linarith)]
        simp [hc]
      show Φ (profilePsi w) * profilePsi w ^ 4 = profilePsi w ^ 2 * clockMarkWeight 2 (profilePsi w) *
        clockFilter m (fun z => (clockFiniteResolvent n z (profilePsi w) :
          MvPolynomial (Fin 2) ℝ).coeff a)
      rw [hfil, markWeight_two]
      simp only [Φ, Set.indicator_of_mem hp2, f]
      field_simp

end Z6

end
