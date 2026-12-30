module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.EntryDeletionOperatorSpectralSupportAux

/-!
# Dominated spectator in a cut closure

The filtered diagonal input handles the closure comparison. The marked trace at one fixed cycle
length bounds the diagonal on the frequency ball. The radial law and localization at inverse power
three then bound its integral.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate

namespace Z6
namespace Auxiliary2986
namespace ClockFilteredDominatedSpectatorBound

universe u

-- Read the real radial identity in the arbitrary universe of the input.
private theorem radialReal
    (K : Type u) [RCLike K]
    (push : ∀ (𝕜 : Type u) (_inst : RCLike 𝕜) (Φ : ℝ → 𝕜)
      (_hΦ : Measurable Φ) (_hInt : Integrable Φ clockRadialMeasure),
      Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
      (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
        ∫ r, Φ r ∂clockRadialMeasure)
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f clockRadialMeasure) :
    Integrable (fun w => f (profilePsi w) * profilePsi w ^ 4) omegaMeasure ∧
    (∫ w, f (profilePsi w) * profilePsi w ^ 4 ∂omegaMeasure) =
      ∫ r, f r ∂clockRadialMeasure := by
  obtain ⟨h, e⟩ := push K inferInstance (fun r => ↑(f r))
    (RCLike.continuous_ofReal.measurable.comp hf) hi.ofReal
  simp only [← RCLike.ofReal_mul] at h e
  refine ⟨by simpa only [RCLike.ofReal_re] using h.re, ?_⟩
  rw [integral_ofReal, integral_ofReal] at e
  exact RCLike.ofReal_injective e

private theorem shapes {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    volumeBiased L β F =
      ∑' A : {A : Finset Site // A.Nonempty}, ((A.val.card : ℝ≥0∞) *
        percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) /
          susceptibility L β * F A.val := by
  rw [volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← tsum_subtype_eq_of_support_subset (s := {A : Finset Site | A.Nonempty})]
  · refine tsum_congr fun A => ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
    ac_rfl
  · intro A h
    by_contra ha
    have he := Finset.not_nonempty_iff_eq_empty.mp ha
    simp [Function.mem_support, he] at h

private theorem diagonal {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {Λ B r : ℝ} (hΛ : 0 < Λ) (hB : 0 ≤ B) (hr : 0 < r)
    (mark : Finset Site → ℝ) (hm : ∀ A, 0 ≤ mark A)
    (F : Finset Site → ℝ≥0) (hF : ∀ A, Λ * mark A ≤ (F A : ℝ))
    (hv : volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B)
    (u : Set Site → ℂ)
    (hp : let prob := fun A : {A : Finset Site // A.Nonempty} =>
            ((A.val.card : ℝ≥0∞) * percolationMeasure L β
              {ω | cluster ω 0 = (A.val : Set Site)}) / susceptibility L β
          (∑' A, prob A * ENNReal.ofReal (mark A.val) * ‖u A.val‖ₑ ^ 2) ≤
            (2 * ∑' A, prob A * ENNReal.ofReal (mark A.val)) / ENNReal.ofReal r) :
    Λ * (clusterInner L β u (fun A => ((finLift mark A : ℝ) : ℂ) * u A)).re ≤
      2 * B / r := by
  have hq : volumeBiased L β (finLift fun A => ENNReal.ofReal (mark A)) ≤
      ENNReal.ofReal (B / Λ) := by
    rw [ENNReal.ofReal_div_of_pos hΛ]
    refine le_trans ?_ (ENNReal.div_le_div_right hv _)
    rw [shapes hb, shapes hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    rw [finLift_coe, finLift_coe, mul_assoc, ← ENNReal.ofReal_coe_nnreal,
      ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hΛ]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      ((le_div_iff₀ hΛ).mpr (by rw [mul_comm]; exact hF _))) _
  rw [shapes hb] at hq
  simp only [finLift_coe] at hq
  have hn := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hb
    (fun A => conj (u A) * (((finLift mark A : ℝ) : ℂ) * u A))
  rw [shapes hb] at hn
  have hu : ‖clusterInner L β u (fun A => ((finLift mark A : ℝ) : ℂ) * u A)‖ ≤
      2 * (B / Λ) / r := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
    refine hn.trans (le_trans (le_of_eq ?_) (hp.trans (ENNReal.div_le_div_right
      (mul_le_mul_right hq _) _)))
    refine tsum_congr fun A => ?_
    rw [finLift_coe, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hm _), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (hm _), ofReal_norm, sq]
    ac_rfl
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hu) hΛ.le).trans_eq ?_
  field_simp

private theorem mark_bounds (L : ℕ) (β : ℝ≥0)
    (cap : Finset Site → Site → Site → ℝ≥0)
    (hc : ∀ A u v, cap A u v ≤ 1)
    (ht : ∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) :
    let mark (A : Finset Site) :=
      (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2
    (∀ A, 0 ≤ mark A) ∧ (∀ A, mark A ≤ normalizedVolume L β A ^ 2) ∧
    (∀ A (t : Site), mark (t +ᵥ A) = mark A) := by
  intro mark
  refine ⟨fun A => by unfold mark; positivity, fun A => ?_, fun A t => ?_⟩
  · rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ ∑ _u ∈ A, ∑ _v ∈ A, (1 : ℝ) := by
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
          exact_mod_cast hc A u v
      _ = (A.card : ℝ) ^ 2 := by simp [sq]
  · unfold mark
    congr 1
    have shift (g : Site → ℝ) : (∑ x ∈ t +ᵥ A, g x) = ∑ x ∈ A, g (t + x) := by
      rw [Finset.vadd_finset_def, Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
      rfl
    rw [shift]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [shift]
    simp only [ht]

private theorem model_bound {Λ B D Ω : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (p : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hi : IntegrableOn (fun w => profilePsi w ^ 2 * p w * clockFilterKernel m (profilePsi w))
      {w | ‖w‖ ≤ Ω} omegaMeasure)
    (hp : ∀ w, ‖w‖ ≤ Ω → Λ * p w ≤ 2 * B / profilePsi w)
    (push : ∀ (f : ℝ → ℝ), Measurable f → Integrable f clockRadialMeasure →
      Integrable (fun w => f (profilePsi w) * profilePsi w ^ 4) omegaMeasure ∧
      (∫ w, f (profilePsi w) * profilePsi w ^ 4 ∂omegaMeasure) =
        ∫ r, f r ∂clockRadialMeasure)
    (h3 : let f (r : ℝ) := (r ^ 3)⁻¹ * clockFilterKernel m r
          Integrable f clockRadialMeasure ∧
          (∫ r, f r ∂clockRadialMeasure) ≤ D * clockFilterKernel m 1 / (m : ℝ) ^ 3) :
    Λ * (∫ w in {w | ‖w‖ ≤ Ω}, profilePsi w ^ 2 * p w *
      clockFilterKernel m (profilePsi w) ∂omegaMeasure) ≤
        2 * B * D * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  let f (r : ℝ) := (r ^ 3)⁻¹ * clockFilterKernel m r
  obtain ⟨hi₃, he⟩ := push f (by unfold f clockFilterKernel; fun_prop) h3.1
  have hmajor := hi₃.const_mul (2 * B)
  have hpoint (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ Ω) :
      Λ * (profilePsi w ^ 2 * p w * clockFilterKernel m (profilePsi w)) ≤
      2 * B * (f (profilePsi w) * profilePsi w ^ 4) := by
    have hr : 0 < profilePsi w := by unfold profilePsi; positivity
    have hk : 0 ≤ clockFilterKernel m (profilePsi w) := by unfold clockFilterKernel; positivity
    calc
      _ = Λ * p w * profilePsi w * (profilePsi w * clockFilterKernel m (profilePsi w)) := by ring
      _ ≤ 2 * B * (profilePsi w * clockFilterKernel m (profilePsi w)) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp (hp w hw)) (mul_nonneg hr.le hk)
      _ = _ := by unfold f; field_simp
  have h := (setIntegral_mono_on (hi.const_mul Λ) hmajor.integrableOn
    (measurableSet_le measurable_norm measurable_const) hpoint).trans
    (setIntegral_le_integral hmajor (ae_of_all _ fun w => by
      unfold f clockFilterKernel profilePsi
      positivity))
  rw [integral_const_mul, integral_const_mul, he] at h
  refine h.trans ((mul_le_mul_of_nonneg_left h3.2 (by positivity : 0 ≤ 2 * B)).trans_eq ?_)
  ring

private theorem combine {Λ B D C E err I J : ℝ} {m : ℕ}
    (hΛ : 0 ≤ Λ) (herr₀ : 0 ≤ err) (hC : 2 * B * D ≤ C) (hE : E ≤ C)
    (hmain : Λ * J ≤ 2 * B * D * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (herr : |I - J| ≤ E * 8 ^ m * err) :
    Λ * I ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + C * Λ * 8 ^ m * err := by
  have hk : 0 ≤ clockFilterKernel m 1 := by rw [clockFilterKernel_one]; positivity
  calc
    _ = Λ * J + Λ * (I - J) := by ring
    _ ≤ 2 * B * D * clockFilterKernel m 1 / (m : ℝ) ^ 3 + Λ * (E * 8 ^ m * err) :=
      add_le_add hmain (mul_le_mul_of_nonneg_left ((le_abs_self _).trans herr) hΛ)
    _ ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + Λ * (C * 8 ^ m * err) := by gcongr
    _ = _ := by ring

end ClockFilteredDominatedSpectatorBound
end Auxiliary2986

open Auxiliary2986.ClockFilteredDominatedSpectatorBound

/-- The spectator estimate uses clock_filtered_spectator_diagonal_profile and the double-mark bound of
alternating_marked_trace_profiles. -/
theorem clock_filtered_dominated_spectator_bound_of_inputs
    (h_clock_filtered_spectator_diagonal_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ cₑ > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (B : ℝ) (profileOrder : ℕ), 1 ≤ profileOrder → 0 ≤ B →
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
        ∀ (Λ : ℝ), 1 ≤ Λ →
        ∀ (cap : Finset Site → Site → Site → ℝ≥0) (F : Finset Site → ℝ≥0),
          (∀ A u v, cap A u v ≤ 1) →
          (∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) →
          (∀ A B u v, A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) →
          let mark (A : Finset Site) :=
            (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2
          (∀ A, Λ * mark A ≤ (F A : ℝ)) →
          volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B →
          ∀ m ≥ 3 * q + 10,
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
          let capClosure := F18.seedClockSum L β fun U _ b c N =>
            let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
              ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                  finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                    (clusterOff U ω x) ∂percolationMeasure L β)
            (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
          let model (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            let θ : UnitAddTorus (Fin 6) :=
              fun j => ((w j / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
            let u := normalizedMark L β θ
            let p := (clusterInner L β u (fun A => ((finLift mark A : ℝ) : ℂ) * u A)).re
            r ^ 2 * p * clockFilterKernel m r
          let μ := omegaMeasure.restrict {w | ‖w‖ ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ))}
          Integrable W capClosure ∧ Integrable model μ ∧
          |(∫ N, W N ∂capClosure) - (∫ w, model w ∂μ)| ≤
            C * 8 ^ m * flowLambda L β ^ (cₑ / 2))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
    (h_clock_radial_profile_pushforward_integral : ∀ (𝕜 : Type*) (inst : RCLike 𝕜) (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure)
    (h_clock_filtered_radial_inverse_power_bound : ∀ (j : ℕ),
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ cₑ > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (B : ℝ) (profileOrder : ℕ), 1 ≤ profileOrder → 0 ≤ B →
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
        ∀ (Λ : ℝ), 1 ≤ Λ →
        ∀ (cap : Finset Site → Site → Site → ℝ≥0) (F : Finset Site → ℝ≥0),
          (∀ A u v, cap A u v ≤ 1) →
          (∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) →
          (∀ A B u v, A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) →
          let mark (A : Finset Site) :=
            (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2
          (∀ A, Λ * mark A ≤ (F A : ℝ)) →
          volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B →
          ∀ m ≥ 3 * q + 10,
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
          let capClosure := F18.seedClockSum L β fun U _ b c N =>
            let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
              ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                  finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                    (clusterOff U ω x) ∂percolationMeasure L β)
            (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
          Integrable W capClosure ∧
          Λ * (∫ N, W N ∂capClosure) ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 +
              C * Λ * 8 ^ m * flowLambda L β ^ (cₑ / 2) := by
  obtain ⟨cₑ, hcₑ, τ₀, hτ₀, profile⟩ :=
    h_clock_filtered_spectator_diagonal_profile Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      rowLoss rowDecay rowWindow rowPower rowWidth
  -- Two labels at a single even position require 4 · 2 + 1408 cycle vertices.
  obtain ⟨τ₁, hτ₁, trace⟩ :=
    h_alternating_marked_trace_profiles 708 inferInstance Cb CopAbs δ (max 2 M_B) c₀ K K' hδ hc₀
      hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨cₑ, hcₑ, min τ₀ τ₁, lt_min hτ₀ hτ₁, ?_⟩
  intro τe hτe hτ' Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst B profileOrder hprofileOrder hB
  have hτ := hτ'.trans (min_le_left _ _)
  have hτ₂ := hτ'.trans (min_le_right _ _)
  obtain ⟨E, hE, L₁, hprofile⟩ :=
    profile τe hτe hτ Klook rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst B profileOrder hprofileOrder hB
  obtain ⟨_, _, L₂, trace⟩ := trace τe hτe hτ₂ Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofileOrder
  obtain ⟨D, _, radial⟩ := h_clock_filtered_radial_inverse_power_bound 3
  refine ⟨max E (2 * B * D), hE.trans_le (le_max_left _ _), max L₁ L₂, ?_⟩
  intro L hL T hs hstop hvar hloss β hb h₀ ht Λ hΛ cap F hc hshift hmono mark hF hv m hm W μ
  obtain ⟨hi, hmodel, herr⟩ :=
    hprofile L ((le_max_left _ _).trans hL) T hs hstop hvar hloss β hb h₀ ht Λ hΛ
      cap F hc hshift hmono hF hv m hm
  have hΛ' := zero_lt_one.trans_le hΛ
  have hflow : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4 flowS xiSqReal chiReal
    positivity
  refine ⟨hi, combine hΛ'.le (Real.rpow_nonneg hflow _) (le_max_right _ _)
    (le_max_left _ _) ?_ herr⟩
  let u (w : EuclideanSpace ℝ (Fin 6)) := normalizedMark L β
    (fun j => ((w j / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle))
  let p (w : EuclideanSpace ℝ (Fin 6)) :=
    (clusterInner L β (u w) (fun A => ((finLift mark A : ℝ) : ℂ) * u w A)).re
  refine model_bound (Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))) hB m p hmodel ?_
    (@radialReal _ Auxiliary504.liftRC h_clock_radial_profile_pushforward_integral)
    (radial m (by omega))
  obtain ⟨hpos, hvol, hinv⟩ := mark_bounds L β cap hc hshift
  let a (j : Fin 708) := if j = 0 then 2 else (0 : ℕ)
  have hn : (∑ j, (a j + 0)) = 2 := by simp [a]
  have htr := (trace L ((le_max_right _ _).trans hL) T hs β hb h₀ ht).1
    a (fun _ => 0) ∅ (fun _ _ => 1)
    (by intro j; by_cases h : j = 0 <;> simp [a, h])
    (by rw [hn]; decide) (by rw [hn]) (by simp) (by simp) (by simp) (by simp)
    0 (fun _ _ => 1) le_rfl (by simp) (by simp)
  have hpf := (htr.2.2.2.2 0 (fun A => ENNReal.ofReal (mark A)) (by simp [a])
    (fun A => ENNReal.ofReal_le_ofReal (hvol A))
    (fun A t => congrArg ENNReal.ofReal (hinv A t))).2.2.2
  intro w hw
  have hr : 0 < profilePsi w := by unfold profilePsi; positivity
  rw [show -(1 / 1000000 : ℝ) = -0.000001 by norm_num] at hw
  exact diagonal hb hΛ' hB hr mark hpos F hF hv (u w) (hpf w hw)

end Z6
