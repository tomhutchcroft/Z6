module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import Z6.Proofs.ClockPairBridgeRemainderCycleIdentity
import Z6.Proofs.ClockPairBridgeRemainderGLawReroot
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux

/-!
# Upper bound for the clock pair-bridge remainder

The remainder `O(R_q,3)` is the genuine exposure of a decorated cycle of rank `q + 2` (the cycle
identity H). After re-rooting at position zero, the catalogue bound compares it with the
alternating measure, which the alternating marked trace and the tested one-block profile identify
with the radial integral of `u ^ q g_z(u)`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2646

theorem aux15_clockTest_bounds {n z : ℝ} (hn : 0 < n) (hz : 0 ≤ z) (hzn : z ≤ n) (k : ℕ) :
    0 ≤ clockTest n z k ∧ clockTest n z k ≤ 1 := by
  have h : z / n ≤ 1 := (div_le_one hn).2 hzn
  have h' : 0 ≤ z / n := div_nonneg hz hn.le
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨pow_nonneg (sub_nonneg.mpr h) _, pow_le_one₀ (sub_nonneg.mpr h) (by linarith)⟩

theorem aux15_clockTest_anti {n z : ℝ} (hn : 0 < n) (hz : 0 ≤ z) (hzn : z ≤ n) {k l : ℕ}
    (hkl : k ≤ l) : clockTest n z l ≤ clockTest n z k := by
  have h : z / n ≤ 1 := (div_le_one hn).2 hzn
  have h' : 0 ≤ z / n := div_nonneg hz hn.le
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact pow_le_pow_of_le_one (sub_nonneg.mpr h) (by linarith) hkl

theorem aux15_test_coe {n z : ℝ} (hn : 0 < n) (hz : 0 ≤ z) (hzn : z ≤ n) (k : ℕ) :
    (((clockTest n z k).toNNReal : ℝ≥0) : ℂ) = clockTest n (z : ℂ) k := by
  rw [Real.coe_toNNReal _ (aux15_clockTest_bounds hn hz hzn k).1]
  simp [clockTest]

theorem aux15_model_measurable (q : ℕ) (z : ℝ) :
    Measurable (fun u : ℝ => u ^ q * clockRadialKernel z u) := by
  unfold clockRadialKernel
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

theorem aux15_model_integrable (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun u : ℝ => u ^ q * clockRadialKernel z u) clockRadialMeasure := by
  unfold clockRadialMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp (disch := positivity) only [ENNReal.toReal_ofReal, smul_eq_mul]
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
  have h : ContinuousOn (fun r : ℝ => clockRadialKernel z r) (Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun r : ℝ => (1 + z * r)⁻¹) _
    exact ContinuousOn.inv₀ (by fun_prop) (fun r hr => by have := hr.1; positivity)
  fun_prop

theorem aux15_finRotate_val (N : ℕ) (i : Fin N) :
    ((finRotate N i : Fin N) : ℕ) = if i.val + 1 = N then 0 else i.val + 1 := by
  cases N with
  | zero => exact i.elim0
  | succ N =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last N
    · subst h; simp
    · have : i.val ≠ N := fun h' => h (Fin.ext h')
      simp [h, this]

theorem aux15_exposureIe_congr (L : ℕ) (β : ℝ≥0) (k : ℕ) (i₀ : Fin (2 * k))
    {a₁ a₂ : Fin (2 * k) → ℕ} (h : a₁ = a₂)
    (F₁ F₂ : (Fin (2 * k) → Bond → Bool) → (Fin (2 * k) → Finset (Fin 6 → ℤ)) →
      (Fin (2 * k) → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞) (hF : F₁ = F₂) :
    exposureIe L β (ContactGraph.cycle k) i₀ a₁ (fun η A ℓ _ => F₁ η A ℓ) =
      exposureIe L β (ContactGraph.cycle k) i₀ a₂ (fun η A ℓ _ => F₂ η A ℓ) := by
  subst h hF
  rfl

theorem aux15_markVector_pair {N : ℕ} (x y i : Fin N) :
    markVector [x, y] i = (if x = i then 1 else 0) + (if y = i then 1 else 0) := by
  simp only [markVector, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> rfl

theorem aux15_abs_le' {X X' I Y E : ℝ} (h : |X - I| ≤ E) (hX : X = X') (hI : I = Y) :
    X' ≤ Y + E := by
  subst hX hI
  linarith [(abs_sub_le_iff.1 h).1]

end Auxiliary2646

set_option linter.unusedVariables false in
open Auxiliary2646 Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound in
theorem clock_pair_bridge_remainder_decorated_upper_bound_of_inputs
    (h_clock_pair_bridge_polynomial_cycle_coefficients : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let n := clockScale L β
        let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
          {e ∈ pivotalBonds (closeAt U cfg) x y |
            x' ∈ clusterOff U (Function.update cfg e false) x ∧
            y' ∈ clusterOff U (Function.update cfg e false) y}
        let O (f : ℕ → ℝ≥0∞) :=
          clusterAverage L β (finLift fun U : Finset Site =>
            ∑ b ∈ U, ∑ c ∈ U,
              ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
                ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                  (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                    ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
        let R (z : ℝ) (N : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun e =>
              e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
        0 < n ∧ 0 < cycleUnitU L β 2 ∧
        (∀ (N : ℕ) (z : ℝ),
          1 - clockTest n z N =
            -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) - z ^ q * R z N) ∧
        ∀ (i : ℕ), 1 ≤ i → i < q →
          letI : NeZero (i + 2) := ⟨by omega⟩
          let a := markVector [⟨1, by omega⟩, Fin.last (i + 1)]
          let mass := O (fun N => ENNReal.ofReal ((n ^ i)⁻¹) * (N.choose i : ℝ≥0∞))
          mass < ⊤ ∧ cycleSum L β (i + 2) a < ⊤ ∧
          mass.toReal = normalizedCycleSum L β (i + 2) a ∧
          Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
          |mass.toReal - (∫ r, r ^ i ∂clockRadialMeasure)| ≤ C * flowLambda L β ^ c)
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_clock_tested_two_contact_block_profile : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ e > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let lam := flowLambda L β
        torusFreqNorm θ * corrLength L β ≤ lam ^ (-(1 / 1000000 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        let u := normalizedMark L β θ
        ∀ z : ℝ, z ∈ Set.Ioc 0 (1 / 2) ∨ z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
          let B := markedBlock L β (fun η _ x y => clockTest (clockScale L β) (z : ℂ)
            (pivotalDist η x y))
          let target : ℂ := (ψ ^ 2 * clockRadialKernel z ψ : ℝ)
          Integrable (fun ω =>
            let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (u A) * B u A) (percolationMeasure L β) ∧
          (z ∈ Set.Ioc 0 (1 / 2) → ‖clusterInner L β u (B u) - target‖ ≤
            C * lam ^ e / z ^ 2) ∧
          (z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
            ‖clusterInner L β u (B u) - target‖ ≤ C * lam ^ e))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (h_clock_connection_thinning_and_profiles :
    (∀ L : ℕ, 1 ≤ L → ∀ γ β : ℝ≥0, 0 < γ → γ ≤ β →
      (β : ℝ≥0∞) < criticalIntensity L → ∀ x : Site,
      open Classical in
      let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
      let q := p γ / p β
      let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
      let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
      let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
      let rhs (r : ℝ) :=
        w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
      0 < p β ∧ Integrable f (percolationMeasure L β) ∧
      (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
        DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
      IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
      let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
      0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r) ∧
    (∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ e₀ > (4 / 1000000 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook : ℝ) (profileOrder : ℕ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    (1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryStanding L δ (max 2 M_B) c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              ∀ (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)), 0 ≤ z →
                z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
                ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
                open Classical in
                let f (x : Site) (ω : Bond → Bool) : ℝ :=
                  if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
                let term (x : Site) :=
                  F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
                let fₖ := (∑' x, term x) / (chiReal L β : ℂ)
                0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
                (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
                ‖fₖ - (1 / (1 + z + (‖k‖ * corrLength L β) ^ 2 / 12) : ℝ)‖ ≤
                  C * flowLambda L β ^ e₀ * (1 + z) ^ 2) ∧
      (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ z ∈ Set.Icc (0 : ℝ) 1,
            let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
            let w (ω : Bond → Bool) :=
              ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
            let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
            z < clockScale L β ∧ 0 < chiReal L β ∧
            Integrable w (percolationMeasure L β) ∧
            |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
              0 < chiReal L γ ∧
              |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β)))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let n := clockScale L β
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (1 : ℝ) (lam ^ (-(1 / 10 : ℝ))),
        let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
          {e ∈ pivotalBonds (closeAt U cfg) x y |
            x' ∈ clusterOff U (Function.update cfg e false) x ∧
            y' ∈ clusterOff U (Function.update cfg e false) y}
        let O (f : ℕ → ℝ≥0∞) :=
          clusterAverage L β (finLift fun U : Finset Site =>
            ∑ b ∈ U, ∑ c ∈ U,
              ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
                ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                  (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                    ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
        let R (z : ℝ) (N : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun e =>
              e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
        let r := 2 * (q / 2 + 1)
        let g := ContactGraph.cycle (q / 2 + 1)
        let index (i : ℕ) (hi : i < r) : Fin g.n := ⟨i, hi⟩
        let low := hq.2.2
        let root := index 1 (by dsimp [r]; omega)
        let j := index 5 (by dsimp [r]; omega)
        let a := markVector [index 2 (by dsimp [r]; omega), index 0 (by dsimp [r]; omega)]
        let test : LabelledTest g a := fun η _ ℓ _ => ENNReal.ofReal (clockTest n z
          (pivotalDist (η j) (ℓ ((finRotate r).symm j)).2 (ℓ j).1))
        let mass := O (fun N => ENNReal.ofReal (R z N))
        let model (u : ℝ) := u ^ q * clockRadialKernel z u
        z ≤ n ∧ 0 < cycleUnitU L β 2 ∧ mass < ⊤ ∧
        mass.toReal = exposureG L β g root a test ∧
        Integrable model clockRadialMeasure ∧
        mass.toReal ≤ (∫ u, model u ∂clockRadialMeasure) + C * lam ^ c := by
  classical
  -- the cycle and its half-rank
  have hq2 : 2 * (q / 2 + 1) = q + 2 := by have := Nat.even_iff.mp hq.1; omega
  have hq0 := hq.2.1
  -- one-block profile
  obtain ⟨e, he, Hb⟩ := h_clock_tested_two_contact_block_profile Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, Hb⟩ := Hb M_B
  -- thinning
  obtain ⟨e₀, -, Ht⟩ := h_clock_connection_thinning_and_profiles.2 δ c₀ K K' hc₀ hc₀₁ hδ Cb CopAbs
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τt, hτt, Ht⟩ := Ht M_B
  -- polynomial coefficients
  obtain ⟨τp, hτp, Hp⟩ := h_clock_pair_bridge_polynomial_cycle_coefficients Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Cboundary rowLoss rowDecay rowWindow rowPower rowWidth
  -- catalogue at the single rank q / 2 + 1
  have hrank : ∀ k ∈ ({q / 2 + 1} : Finset ℕ), 2700 ≤ 2 * k := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    omega
  obtain ⟨γ₀, hγ₀, -, Hc⟩ := h_finite_decorated_cycle_catalogue_bounds {q / 2 + 1} hrank Cb CopAbs
    δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cc, hcc, Hc⟩ := Hc γ₀ hγ₀ le_rfl
  obtain ⟨τc, hτc, Hc⟩ := Hc (max 2 M_B)
  -- alternating marked trace
  obtain ⟨τm, hτm, Hm⟩ := h_alternating_marked_trace_profiles (q / 2 + 1) inferInstance Cb CopAbs
    δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  -- scales
  obtain ⟨Ds, -, Ns, Hs⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨min (min τb τt) (min τp (min τc τm)),
    lt_min (lt_min hτb hτt) (lt_min hτp (lt_min hτc hτm)), ?_⟩
  intro τe hτe hτe' earlyCut earlyErr Cfixed
  have hτb' : τe ≤ τb := hτe'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτt' : τe ≤ τt := hτe'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτp' : τe ≤ τp := hτe'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτc' : τe ≤ τc :=
    hτe'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτm' : τe ≤ τm :=
    hτe'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cp, -, Hp⟩ := Hp τe hτe hτp' earlyCut earlyErr Cfixed
  refine ⟨min cc (min e (0.000002 : ℝ)), lt_min hcc (lt_min he (by norm_num)), ?_⟩
  intro Klook rco rmo rto Re ae rR rT rC CI Cweak Cop Cprofile Cmark Cform
    c1 c2 c3 c4 c5 c6 c7 c8 profileOrder hpo
  obtain ⟨Cb', hCb', Lb, Hb⟩ := Hb τe hτe hτb' Klook rco rmo rto Re ae rR rT rC CI Cweak Cop
    Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 profileOrder hpo
  obtain ⟨Ct, -, Lt, Ht⟩ := (Ht τe hτe hτt' rco rmo rto Re ae rR rT rC CI Cweak Cop
    c1 c2 c3 c4 c5 c6 c7 c8 Klook profileOrder Cprofile Cmark Cform).1 hpo
  obtain ⟨Cp, -, Lp, Hp⟩ := Hp Klook profileOrder rco rmo rto Re ae rR rT rC CI Cweak Cop
    Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 hpo
  obtain ⟨Cc, hCc, Lc, Hc⟩ := Hc τe hτe hτc' Klook profileOrder rco rmo rto Re ae rR rT rC CI
    Cweak Cop Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 hpo
  obtain ⟨C₀, hC₀, Lm, Hm⟩ := Hm τe hτe hτm' Klook profileOrder rco rmo rto Re ae rR rT rC CI
    Cweak Cop Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 hpo
  refine ⟨Cc + C₀ * Cb' + C₀, by positivity,
    max (max (max Lb Lt) (max Lp Lc)) (max Lm (max Ns 1)), ?_⟩
  intro L hL T hentry hstop hposl hfixed β hb hs ht
  have hLb : Lb ≤ L := by omega
  have hLt : Lt ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hLc : Lc ≤ L := by omega
  have hLm : Lm ≤ L := by omega
  have hLs : Ns ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hl0, hl1, hn1, -⟩ := Hs L hLs T hentry.1 β hb hs ht
  have hβ : 0 < β := by
    have := (Auxiliary269.lambda_le_of_stopped hL1 hentry.1 hb hs ht).1
    exact NNReal.coe_pos.mp (by linarith)
  intro n lam z hz bridges O R r g index low root j a test mass model
  have hn0 : 0 < n := by linarith
  have hz0 : 0 ≤ z := by linarith [hz.1]
  have hzn : z < n := by
    have := (Ht L hLt T hentry hstop β hb hs ht z 0 hz0 hz.2 (by simp; positivity)).2.2.1
    exact this
  have hu : 0 < cycleUnitU L β 2 := (Hp L hLp T hentry hstop hfixed β hb hs ht).2.1
  have hH := aux30_remainder_cycle_identity hL1 hβ hb q hq z hn0 hz0 hzn.le hu
  have hInt : Integrable model clockRadialMeasure := aux15_model_integrable q hz0
  refine ⟨hzn.le, hu, hH.1, hH.2, hInt, ?_⟩
  -- data of the marked trace at half-rank m = q / 2 + 1
  have hm3 : 3 < q / 2 + 1 := by omega
  let j2 : Fin (q / 2 + 1) := ⟨2, by omega⟩
  let a' : Fin (q / 2 + 1) → ℕ := fun i => (if i.val = 0 then 1 else 0) + (if i.val = 1 then 1 else 0)
  let b' : Fin (q / 2 + 1) → ℕ := fun _ => 0
  let test' : Fin (q / 2 + 1) → ℕ → ℝ≥0 :=
    fun i k => if i = j2 then (clockTest n z k).toNNReal else 1
  let prof : Fin (q / 2 + 1) → EuclideanSpace ℝ (Fin 6) → ℝ :=
    fun _ w => clockRadialKernel z (profilePsi w)
  have hsum' : ∑ i : Fin (q / 2 + 1), (a' i + b' i) = 2 := by
    simp only [a', b', add_zero, Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 1 else 0),
      Fin.sum_univ_eq_sum_range (fun i => if i = 1 then 1 else 0)]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 0 < q / 2 + 1 by omega, show 1 < q / 2 + 1 by omega,
      ite_true, Nat.reduceAdd]
  have hj3 : (j2 + 1 : Fin (q / 2 + 1)).val = 3 := by
    rw [Fin.val_add]
    simp only [j2, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega : q / 2 + 1 ≠ 1)]
    exact Nat.mod_eq_of_lt (by omega)
  have hblock : ∀ θ : UnitAddTorus (Fin 6),
      torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-0.000001 : ℝ) →
      ‖clusterInner L β (normalizedMark L β θ)
          (markedBlock L β (fun η _ x y => ((test' j2 (pivotalDist η x y) : ℝ≥0) : ℂ))
            (normalizedMark L β θ)) -
        ((profilePsi (Auxiliary727.freq L β θ) ^ 2 * prof j2 (Auxiliary727.freq L β θ) : ℝ) : ℂ)‖ ≤
        Cb' * lam ^ e := by
    intro θ hθ
    rw [show (-0.000001 : ℝ) = -(1 / 1000000 : ℝ) by norm_num] at hθ
    have hb1 := (Hb L hLb T hentry hstop β hb hs ht θ hθ z (.inr hz)).2.2 hz
    rw [Auxiliary727.psi_eq] at hb1
    simp only [test', ite_true, aux15_test_coe hn0 hz0 hzn.le]
    exact hb1
  have HT := (Hm L hLm T hentry β hb hs ht).1 a' b' {j2} test'
    (fun i => by simp only [a', b']; split_ifs <;> omega)
    (by rw [hsum']; norm_num) (by rw [hsum']; omega) (by simp)
    (fun i hi => by
      rw [Finset.mem_singleton] at hi
      subst hi
      refine ⟨by simp [a', j2], by simp only [a', hj3]; norm_num, rfl, ?_⟩
      rw [Finset.mem_singleton, Fin.ext_iff, hj3]
      simp [j2])
    (fun i k => by
      simp only [test']
      split_ifs
      · exact Real.toNNReal_le_one.mpr (aux15_clockTest_bounds hn0 hz0 hzn.le k).2
      · exact le_rfl)
    (fun i hi k => by
      rw [Finset.mem_singleton] at hi
      simp [test', hi])
    (Cb' * lam ^ e) prof (by positivity)
    (fun i _ => ⟨Auxiliary727.ker_meas z, fun w => Auxiliary727.ker_bounds hz0 w⟩)
    (fun i hi θ hθ => by
      rw [Finset.mem_singleton] at hi
      subst hi
      exact hblock θ hθ)
  let root0 : Fin g.n := index 0 (by dsimp [r]; omega)
  have ha_val : ∀ i : Fin g.n, a i = (if i.val = 2 then 1 else 0) + (if i.val = 0 then 1 else 0) := by
    intro i
    simp only [a]
    rw [aux15_markVector_pair]
    simp only [index, Fin.ext_iff, eq_comm]
  have hprod : ∀ x : ℝ, ∏ i : Fin (q / 2 + 1),
      ((if a' i = 0 then 1 else if a' i = 1 then x else x + 2 * x ^ 2) *
        (if b' i = 0 then 1 else if b' i = 1 then x else x + 2 * x ^ 2)) = x ^ 2 := by
    intro x
    rw [Finset.prod_eq_mul (⟨0, by omega⟩ : Fin (q / 2 + 1)) ⟨1, by omega⟩
      (by simp [Fin.ext_iff])]
    · simp [a', b']
      ring
    · intro c _ hc
      have h0 : c.val ≠ 0 := fun h => hc.1 (Fin.ext h)
      have h1 : c.val ≠ 1 := fun h => hc.2 (Fin.ext h)
      simp only [a', b', h0, h1, ↓reduceIte, add_zero, mul_one]
    · simp
    · simp
  have habs := HT.2.2.2.1
  have hmain : exposureIe L β g root0 a test ≤
      (∫ u, model u ∂clockRadialMeasure) + C₀ * (Cb' * lam ^ e + lam ^ (0.000002 : ℝ)) := by
    refine aux15_abs_le' habs ?_ ?_
    · beta_reduce
      unfold alternatingCycleMeasure
      refine aux15_exposureIe_congr L β (q / 2 + 1) _ ?_ _ _ ?_
      · funext i
        have hai := ha_val i
        simp only [a', b', ContactGraph.cycle, beq_iff_eq]
        rw [hai]
        split_ifs <;> omega
      · funext η A ℓ
        simp only [test']
        refine (Finset.prod_eq_single (⟨5, by omega⟩ : Fin (2 * (q / 2 + 1))) ?_ ?_).trans ?_
        · intro i _ hij
          split_ifs with h1 h2
          · exfalso
            apply hij
            have h2' := congrArg Fin.val h2
            simp only [j2] at h2'
            ext
            simp only []
            omega
          · simp
          · rfl
        · intro h
          exact absurd (Finset.mem_univ _) h
        · simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, j2]
          rfl
    · beta_reduce
      rw [← (clock_radial_profile_pushforward_integral (𝕜 := ℝ) model
        (aux15_model_measurable q z) hInt).2]
      congr 1
      funext w
      simp only [prof, model, Finset.prod_singleton, RCLike.ofReal_real_eq_id, id_eq]
      rw [hprod, hq2]
      ring
  -- re-rooting and the catalogue comparison
  have hrr : exposureG L β g root a test = exposureG L β g root0 a test :=
    aux30_exposureG_pivotal_reroot (k := q / 2 + 1) L β root root0 a
      (fun N => ENNReal.ofReal (clockTest n z N)) j ((finRotate r).symm j) j
  have hsa : ∑ i, a i = 2 := by
    simp only [a, aux15_markVector_pair, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let tp : Fin 1 ↪ Fin g.n := ⟨fun _ => j, fun x y _ => Subsingleton.elim x y⟩
  have htp : ∀ x, tp x = j := fun _ => rfl
  have hcat : exposureG L β g root0 a test ≤ exposureIe L β g root0 a test + Cc * lam ^ cc := by
    have h := (Hc L hLc T hentry β hb hs ht (q / 2 + 1) (Finset.mem_singleton_self _) a
      (fun i => by rw [ha_val i]; split_ifs <;> omega) (by rw [hsa]) (by rw [hsa]; norm_num)
      ).2.2.2.2.2.2 1 tp (by norm_num)
      (fun x => ⟨by rw [htp]; simp [ContactGraph.cycle, j, index], by rw [htp, ha_val]; rfl⟩)
      (fun x e i h => by
        rw [ha_val i]
        have hv := aux15_finRotate_val (2 * (q / 2 + 1)) e
        have hends : g.ends e = (e, finRotate (2 * (q / 2 + 1)) e) := rfl
        rw [hends, htp] at h
        rcases h with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have he5 : e.val = 5 := by rw [h1]
          have hi : i.val = (finRotate (2 * (q / 2 + 1)) e : Fin _).val := by rw [h2]
          rw [hv] at hi
          split_ifs at hi <;> split_ifs <;> omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have hie : i.val = e.val := by rw [h1]
          have h5 : (finRotate (2 * (q / 2 + 1)) e : Fin _).val = 5 := by rw [h2]
          rw [hv] at h5
          split_ifs at h5
          split_ifs <;> omega)
      (fun x y hxy => absurd (Subsingleton.elim x y) hxy)
      (fun v : Fin 1 → ℕ => ENNReal.ofReal (clockTest n z (v 0)))
      (fun v w hvw => ENNReal.ofReal_le_ofReal (aux15_clockTest_anti hn0 hz0 hzn.le (hvw 0)))
      (fun v => ENNReal.ofReal_le_one.mpr (aux15_clockTest_bounds hn0 hz0 hzn.le _).2)
      (fun _ _ => 1) (fun _ _ => le_rfl)
    simp only [one_mul] at h
    exact h
  -- exponents
  have hle1 : lam ^ cc ≤ lam ^ (min cc (min e (0.000002 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (min_le_left _ _)
  have hle2 : lam ^ e ≤ lam ^ (min cc (min e (0.000002 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hl0 hl1 ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : lam ^ (0.000002 : ℝ) ≤ lam ^ (min cc (min e (0.000002 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hl0 hl1 ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := mul_le_mul_of_nonneg_left hle1 hCc.le
  have h2 := mul_le_mul_of_nonneg_left hle2 (mul_nonneg hC₀.le hCb'.le)
  have h3 := mul_le_mul_of_nonneg_left hle3 hC₀.le
  rw [hH.2, hrr]
  nlinarith

end Z6
