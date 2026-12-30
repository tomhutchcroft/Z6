module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux9
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3
import Z6.Assembly.StoppedScaleWindow
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt

/-! # Two-frequency marked cycle profile -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary2984.TwoFrequencyMarkedCycleProfile

namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

private theorem compare_model {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hξ : 0 < corrLength L β) (hlam : 0 < flowLambda L β)
    (hchart : omega0 L β < Real.pi * corrLength L β)
    {i : Fin (2*m)} (hi : 0 < i.val) {k : Auxiliary1208.Freq} (hk : position L β k ≤ 1)
    (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ p, 0 ≤ profile j p ∧ profile j p ≤ 1)
    (f : Auxiliary1208.Freq → ℂ) (hgood_cont : Continuous f)
    {Bq Bt ε : ℝ} (hBq : 0 ≤ Bq) (hBt : 0 ≤ Bt) (hε : 0 ≤ ε)
    (htailc : ∀ v : Vec, ‖v‖ ≤ 1 →
      ∫ z in {z : Vec | ‖z‖ ≤ innerScale L β}ᶜ, |profilePsi z ^ (2*m-i.val+1) *
        profilePsi (z+v) ^ (i.val+1) * ∏ j ∈ J, profile j z| ∂omegaMeasure ≤ Bt * little L β)
    (hpieces : let s := {p | position L β p ≤ innerScale L β}
      (∫ p in s, ‖f p - continuumModel L β i k J profile p‖ ∂nuMeasure L β) / continuumC4 ≤
        Bq * (ε + little L β) ∧
      (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ Bq * little L β) :
    let w := Auxiliary727.freq L β
    let model := fun p => profilePsi p ^ (2*m-i.val+1) *
      profilePsi (p+w k) ^ (i.val+1) * ∏ j ∈ J, profile j p
    ‖(∫ p, f p ∂nuMeasure L β) / (continuumC4 : ℂ) -
      ((profilePsi (w k)^2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
      (Bq+Bq+Bt) * (ε+little L β) := by
  intro w model
  let lam := flowLambda L β
  let Ω₀ := omega0 L β
  -- Split at the coefficient ball `size ≤ Ω₀/2` (Aux8 `model_split`, Aux9 `split_bound`).
  let R := Ω₀ / 2
  let s := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ R}
  let c := profilePsi (w k) ^ 2
  have hR : R < Real.pi * corrLength L β := by
    have h := hchart
    have hΩ : 0 < Ω₀ := Real.rpow_pos_of_pos hlam _
    exact (half_le_self hΩ.le).trans_lt h
  have hc : |c| ≤ 1 := by
    have h := profile_mem (w k)
    rw [abs_of_nonneg (pow_nonneg h.1 2)]
    exact pow_le_one₀ h.1 h.2
  have hwk : ‖w k‖ ≤ 1 := (frequency_chart_norm hξ.le k).trans_le hk
  have hw_meas : Measurable w := by
    refine (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
    exact measurable_const.mul (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ))).measurable.comp (measurable_pi_apply j)))
  have hmodel_meas : Measurable model := by
    have hψ : Measurable profilePsi := by unfold profilePsi; fun_prop
    exact ((hψ.pow_const _).mul ((hψ.comp (measurable_id.add_const _)).pow_const _)).mul
      (Finset.measurable_prod J fun j hj => (hp j hj).1)
  have hmodel_le (z : Vec) : ‖model z‖ ≤ 1 := by
    have h₁ := profile_mem z
    have h₂ := profile_mem (z + w k)
    have hprod := Finset.prod_le_one₀ (s := J) (f := fun j => profile j z)
      (fun j hj => ((hp j hj).2 z).1) (fun j hj => ((hp j hj).2 z).2)
    have hn := Finset.prod_nonneg (s := J) (f := fun j => profile j z) fun j hj => ((hp j hj).2 z).1
    have ha := pow_nonneg h₁.1 (2*m-i.val+1)
    have hb' := pow_nonneg h₂.1 (i.val+1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hb') hn)]
    have hm1 : ∀ a b : ℝ, a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun _ _ ha hb hb1 => (mul_le_of_le_one_left hb ha).trans hb1
    exact hm1 _ _ (hm1 _ _ (pow_le_one₀ h₁.1 h₁.2) hb' (pow_le_one₀ h₂.1 h₂.2)) hn hprod
  have hFw : IntegrableOn (fun θ => model (w θ)) s (nuMeasure L β) :=
    (integrable_const (1 : ℝ)).mono' (hmodel_meas.comp hw_meas).aestronglyMeasurable
      (ae_of_all _ fun θ => hmodel_le (w θ))
  have hT : ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |model z| ∂omegaMeasure ≤
      Bt * lam ^ (0.000002 : ℝ) :=
    htailc (w k) hwk
  exact split_bound hξ R hR _ hgood_cont model
    (integrable_profile i hi (w k) J profile hp) c hc
    Bq Bq Bt ε (lam ^ (0.000002 : ℝ)) hBq hBt hε hFw hpieces.1 hpieces.2 hT
end Auxiliary2984.TwoFrequencyMarkedCycleProfile

set_option linter.unusedVariables false in
/-- cyc:phased-trace -/
theorem two_frequency_marked_cycle_profile_alt_of_inputs
    (h_even_cycle_trace_and_volume_truncation : ∀ (m : ℕ) (_ : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ D > (0 : ℝ), ∀ (a b : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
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
            let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
                (A C : Sh) (z : Fin 6 → ℤ) =>
              mFourier z θ * markedContactKernel L β
                (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
                  ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
            let block := fun θ f test A C => ∑' z, term θ f test A C z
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
            let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
              ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
            let tr := fun H => ∑' A, wordTerm H A
            ∀ test : Fin m → ℕ → ℝ≥0, (∀ j n, test j n ≤ 1) →
              let fe := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ a j)
              let fo := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ b j)
              let H := fun θ j (A C : Sh) => ((Z A : ℂ) ^ a j) *
                block θ (fun E => (Z E : ℂ) ^ b j) (test j) A C
              let cap := flowLambda L β ^ (-ν)
              let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => if k j = 0 ∨ Z A ≤ cap
                then ENNReal.ofReal (Z A ^ k j) else 0
              let ordinary := Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ n, test j n = 1
              (∀ θ j A C, Summable (term θ (fun E => (Z E : ℂ) ^ b j) (test j) A C)) ∧
              (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
              mass fe fo test < ⊤ ∧
              (ordinaryMass a b test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
              ((Finset.univ.filter (fun j => 0 < a j)).card +
                  (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 →
                2 ≤ ordinary.card →
                mass fe fo test ≤ ENNReal.ofReal (C * flowLambda L β ^ (-D)) ∧
                mass fe fo test - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * flowLambda L β ^ P)))
    (h_compressed_two_frequency_marked_kernel : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let lam := flowLambda L β
            let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
            let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
            let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
            let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
            let u := normalizedMark L β
            let T := contactOperator L β
            let r := markRayleigh L β
            (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
              sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
                ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
            ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
              IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
              ∀ v ∈ clusterHilbert L β θ₂,
                let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
                let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
                let inner := clusterInner L β (Q (u θ₂)) v
                sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
                  ENNReal.ofReal ((C₀ * b) ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v)
    (h_volume_marked_frequency_change : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let d := flowLambda L β
        let Ω := d ^ (-(1 / 1000000 : ℝ))
        let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
        ∀ p k : UnitAddTorus (Fin 6),
        (∀ θ ∈ [p, k, p + k], torusFreqNorm θ * corrLength L β ≤ 2 * Ω) →
        let u := normalizedMark L β
        let F A := conj (u (p + k) A) * (normalizedVolume L β A : ℂ) * fourierMark k A * u p A
        Integrable (fun q => F q.1) (rootedLaw L β) ∧
        ‖clusterInner L β (u (p + k)) (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * u p A) -
          (ψ k * Real.sqrt (ψ p * ψ (p + k)) : ℝ)‖ ≤ C * Ω ^ 2 * d ^ (2 / 100000 : ℝ))
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
        let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
        let d := flowLambda L β
        let Ω := d ^ (-(1 / 1000000 : ℝ))
        (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_capped_cycle_excluded_even_shapes : ∀ (m : ℕ) (_ : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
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
            let lam := flowLambda L β
            let cap := lam ^ (-1 / 28800 : ℝ)
            let good := fun A : Finset (Fin 6 → ℤ) =>
              boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
            let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
            ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
              let n := ∑ j, (a j + b j)
              (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
              (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
              (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
              let full := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k j)
              let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (mark (k j) A).re
              let allowed := fun j A => if good A then cut a j A else 0
              (∑' A : Sh, if good A.val then 0 else prob A) ≤ ENNReal.ofReal (C₀ * lam ^ (59 / 100 : ℝ)) ∧
              mass (full a) (full b) test < ⊤ ∧
              ENNReal.ofReal (ordinaryMass a b test) - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C₀ * lam) ∧
              mass (cut a) (cut b) test - mass allowed (cut b) test ≤
                ENNReal.ofReal (C₀ * lam ^ (1 / 100 : ℝ)))
    (h_wide_ball_trace_word_expansion : ∀ (m : ℕ) (_ : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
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
            let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
                (A C : Sh) (z : Fin 6 → ℤ) =>
              mFourier z θ * markedContactKernel L β
                (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
                  ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
            let block := fun θ f test A C => ∑' z, term θ f test A C z
            let lam := flowLambda L β
            let Ω := lam ^ (-1 / 128 : ℝ)
            let cap := lam ^ (-1 / 28800 : ℝ)
            let good := fun A : Finset (Fin 6 → ℤ) =>
              boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
            let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
            let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
              ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
            let tr := fun H => ∑' A, wordTerm H A
            let w := fun θ : UnitAddTorus (Fin 6) =>
              WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
                ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
            let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
              normalizedMark L β θ A.val
            let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
            (∀ θ ∈ ball, ∀ v ∈ clusterHilbert L β θ,
              sq (fun A => B v A - ((profilePsi (w θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A)
                ≤ ENNReal.ofReal ((C₀ * lam ^ (1 / 288 : ℝ)) ^ 2) * sq v) ∧
            ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
              let n := ∑ j, (a j + b j)
              (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
              (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
              (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
              let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
              let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
              let lead := fun θ j (A C : Sh) =>
                if j ∈ J then actual θ j A C else
                  (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
                   else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
              let choices := (Finset.univ \ J).powerset
              let H := fun θ j (A C : Sh) =>
                if good A ∧ good C then mark (a j) A * actual θ j A C else 0
              let word := fun θ (S : Finset (Fin m)) j (A C : Sh) =>
                if good A ∧ good C then mark (a j) A *
                  (if j ∈ S then actual θ j A C - lead θ j A C else lead θ j A C) else 0
              (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧
                (∀ S ∈ choices, Summable (wordTerm (word θ S))) ∧
                tr (H θ) = ∑ S ∈ choices, tr (word θ S)) ∧
              (∑ S ∈ choices.erase ∅, ∫⁻ θ in ball, ‖tr (word θ S)‖ₑ ∂nuMeasure L β) ≤
                ENNReal.ofReal (C₀ * lam ^ (1 / 576 - (n : ℝ) / 28800)))
    (h_shifted_run_frequency_tails : ∀ (m : ℕ) (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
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
            let G := flowG L β
            let χ := chiReal L β
            let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
            let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
              mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
                (normBlock A C : ℂ)
            let block := fun θ A C => ∑' z, term θ A C z
            let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
              (sq (B v.val)) ^ (1 / 2 : ℝ)
            let lam := flowLambda L β
            let Ω := lam ^ (-1 / 128 : ℝ)
            let Ω₀ := lam ^ (-0.000001 : ℝ)
            let size := fun θ => torusFreqNorm θ * corrLength L β
            let hs := fun θ => (∑' (A : Sh) (C : Sh), prob A * prob C * ‖block θ A C‖ₑ ^ 2) ^ (1 / 2 : ℝ)
            (∀ θ A C, Summable (term θ A C)) ∧
            (∀ p k : EuclideanSpace ℝ (Fin 6), ‖k‖ ≤ 1 →
              profilePsi p / C₀ ≤ profilePsi (p + k) ∧ profilePsi (p + k) ≤ C₀ * profilePsi p) ∧
            ∀ k, size k ≤ 1 →
              (∀ p, size p ≤ Ω₀ / 2 → size p ≤ Ω₀ ∧ size (p + k) ≤ Ω₀) ∧
              (∀ p, Ω < size p → Ω / 2 ≤ size p ∧ Ω / 2 ≤ size (p + k) ∧
                op p ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) ∧
                op (p + k) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ))) ∧
              ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
                let freq := fun (θ : UnitAddTorus (Fin 6)) (t : Bool) => if t then θ + k else θ
                ENNReal.ofReal (lam ^ (-2 / 28800 : ℝ)) *
                  (∫⁻ θ in {θ | Ω < size θ}, hs (freq θ a) * hs (freq θ b) *
                    ∏ j, op (freq θ (s j)) ∂nuMeasure L β) ≤
                    ENNReal.ofReal (C₀ * lam ^ (1 / 100 : ℝ)))
    (m : ℕ) [NeZero m] (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        ∀ (i : Fin (2 * m)) (k : UnitAddTorus (Fin 6)), 0 < i.val →
          torusFreqNorm k * corrLength L β ≤ 1 →
          ∀ (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0), J.card ≤ 1 →
          (∀ j ∈ J, i.val < 2 * j.val + 1 ∧ 2 * j.val ≠ i.val ∧
            2 * (j + 1).val ≠ i.val ∧ j ≠ 0 ∧ j + 1 ≠ 0) →
          (∀ j n, test j n ≤ 1) → (∀ j ∉ J, ∀ n, test j n = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let graph := ContactGraph.cycle m
            let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
            let a := markVector [root, i]
            let component := fun (part : ℂ → ℝ) => exposureIe L β graph root a
              (fun η _ ℓ v =>
                ENNReal.ofReal (part (∑ s : Fin (a root), ∑ t : Fin (a i),
                  mFourier (v i t - v root s) k)) *
                  ∏ j : Fin (2 * m), if graph.odd j then
                    (test ⟨j.val / 2, by omega⟩
                      (pivotalDist (η j) (ℓ ((finRotate (2 * m)).symm j)).2 (ℓ j).1) : ℝ≥0∞) else 1)
            let phased := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
              Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
            let model := fun p => profilePsi p ^ (2 * m - i.val + 1) *
              profilePsi (p + w k) ^ (i.val + 1) * ∏ j ∈ J, profile j p
            Integrable model omegaMeasure ∧
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ → Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            ‖phased - ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
              C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ)) := by
  classical
  let evI (i : Fin (2*m)) j := markVector [0,i] (Auxiliary170.even j)
  let odI (i : Fin (2*m)) j := markVector [0,i] (Auxiliary170.odd j)
  obtain ⟨τ₁, hτ₁, hbase_τ⟩ := h_even_cycle_trace_and_volume_truncation m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, htail_τ⟩ := h_shifted_run_frequency_tails m hr Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, hd_τ⟩ := h_capped_cycle_excluded_even_shapes m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₄, hτ₄, hvertex_τ⟩ := h_volume_marked_frequency_change Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₅, hτ₅, hwide_τ⟩ := h_wide_ball_trace_word_expansion m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₆, hτ₆, hcompression_τ⟩ := h_compressed_two_frequency_marked_kernel Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₇, hτ₇, hrates_τ⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ (min τ₂ (min τ₃ (min τ₄ (min τ₅ (min τ₆ τ₇))))), lt_min hτ₁ (lt_min hτ₂ (lt_min hτ₃ (lt_min hτ₄ (lt_min hτ₅ (lt_min hτ₆ hτ₇))))), ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hle₁ : τe ≤ τ₁ := hτle.trans (min_le_left _ _)
  have hle₂ : τe ≤ τ₂ := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : τe ≤ τ₃ := hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle₄ : τe ≤ τ₄ := hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle₅ : τe ≤ τ₅ := hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle₆ : τe ≤ τ₆ := hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle₇ : τe ≤ τ₇ := hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨Dq,_,hbase⟩ := hbase_τ τe hτe hle₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hfam (i : Fin (2*m)) := hbase (evI i) (odI i) 1 1 zero_lt_one zero_lt_one
  choose Cq hCq Lq hq using hfam
  obtain ⟨Ct,hCt,Lt,htail⟩ := htail_τ τe hτe hle₂ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cd,hCd,Ld,hd⟩ := hd_τ τe hτe hle₃ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cv,hCv,Lv,hvertex⟩ := hvertex_τ τe hτe hle₄ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cw,hCw,Lw,hwide⟩ := hwide_τ τe hτe hle₅ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cc,hCc,Lc,hcompression⟩ := hcompression_τ τe hτe hle₆ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cr,hCr,Lr,hrates⟩ := hrates_τ τe hτe hle₇ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Lz, hz⟩ := hbase (fun _ => 0) (fun _ => 0) 1 1 one_pos one_pos
  obtain ⟨V,hV,Nv,hv⟩ := Auxiliary1457.stoppedVolumeData 3 δ M c₀ K K' hc₀ hc₁
  obtain ⟨g,hg,_,_,_,_,_,_,Ng,hscale⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  let D := 4 + Cr + Cv + Cd + V
  have hD : 4 ≤ D := by unfold D; linarith only [hCr,hCv,hCd,hV]
  have hD' : 0 < D := by linarith only [hD]
  obtain ⟨Ls, hs⟩ := Auxiliary269.exists_entryJ_small hc₀
    (lt_min zero_lt_one (lt_min (pow_pos (inv_pos.mpr hD') 50000)
      (by positivity : (0:ℝ) < (1/2:ℝ)^(1000000:ℝ))))
  obtain ⟨Bt, hBt, htailc⟩ := model_tail_const m
  let Bq := totalCost m (rowConstant Cw Cc Ct) (scaleConstant g) (innerConst m D) Ct
  have hBq : 0 ≤ Bq := total_nonneg m (by unfold rowConstant; positivity) hD hCt.le
  let B := Bq + Bq + Bt
  refine ⟨2*Cd+B,by dsimp [B]; positivity,1+Ls+Lt+Ld+Lv+Lw+Lc+Lr+Lz+Nv+Ng+Finset.univ.sup Lq,?_⟩
  intro L hL T hhist β hb htime hT w tested me integrand Ω₀ i k hi hk J test hcard hiso
    htest hone ε profile hε hp hme graph root a component phased model
  have hL₁ : 1 ≤ L := by omega
  refine ⟨Auxiliary2984.TwoFrequencyMarkedCycleProfile.integrable_profile i hi (w k) J profile hp, fun j _ θ _ => Auxiliary2984.TwoFrequencyMarkedCycleProfile.integrable_tested hL₁ hb θ (test j) (htest j), ?_⟩
  let fa := Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β (evI i)
  let fb := Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β (odI i)
  have hLq : Lq i ≤ L := (Finset.le_sup (f := Lq) (Finset.mem_univ i)).trans (by omega)
  have hbase' := hq i L hLq T hhist β hb htime hT test htest
  have hfin := (Auxiliary2984.TwoFrequencyMarkedCycleProfile.total_weight L β test fa fb).trans_lt hbase'.2.2.2.1
  have hri : root ≠ i := fun he => (show i.val ≠ 0 by omega) (congrArg Fin.val he.symm)
  have hstop := Auxiliary269.lambda_le_of_stopped hL₁ hhist.1 hb htime hT
  obtain ⟨_, hlam, hξ, hid⟩ := Auxiliary269.stopped_facts hL₁ hb hstop.1
  have hsmall := le_min_iff.mp (hstop.2.trans (hs L (by omega) hL₁))
  have hlam₁ : flowLambda L β ≤ 1 := hsmall.1
  have hU : 0 < cycleUnitU L β (2*m) := by
    have hG := Auxiliary243.flowG_pos hL₁ hb
    have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
    unfold cycleUnitU
    positivity
  have hmass : (∑' A : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Tuple m, Auxiliary2984.TwoFrequencyMarkedCycleProfile.testedAtom L β 0 test A * ((A 0).card * (A i).card : ℝ≥0∞)) ≠ ⊤ := by
    intro he
    have hrw (A : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Tuple m) : Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β root test fa fb A =
        Auxiliary2984.TwoFrequencyMarkedCycleProfile.testedAtom L β 0 test A * ((A 0).card * (A i).card : ℝ≥0∞) / ENNReal.ofReal (cycleUnitU L β (2*m)) :=
      Auxiliary2984.TwoFrequencyMarkedCycleProfile.full_weight L β root i hb test A
    change (∑' A, Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β root test fa fb A) < ⊤ at hfin
    rw [show (∑' A, Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β root test fa fb A) = _ from tsum_congr hrw] at hfin
    simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,he] at hfin
    rw [ENNReal.top_mul (by simp)] at hfin
    exact hfin.false
  have hI (e : Fin m → ℕ) j (A : Finset Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) (z : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) :
      Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β e j (z +ᵥ A) = Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β e j A := by
    simp [Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt,normalizedVolume,Set.encard_coe_eq_coe_finsetCard]
  change ‖Auxiliary2984.TwoFrequencyMarkedCycleProfile.phasedSum L β root i k test - _‖ ≤ _
  rw [Auxiliary2984.TwoFrequencyMarkedCycleProfile.phase_as_mass L β root i hri hb hU test k hmass]
  let lam := flowLambda L β
  let cap := lam ^ (-1 / 28800 : ℝ)
  let good (A : Finset Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) := boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
  let clip (e : Fin m → ℕ) j (A : Finset Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) :=
    if e j = 0 ∨ normalizedVolume L β A ≤ cap then Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β e j A else 0
  let ga := fun j A => if good A then clip (evI i) j A else 0
  let gb := clip (odI i)
  have hbound (j : Fin m) : evI i j ≤ 2 ∧ odI i j ≤ 2 := by
    constructor <;> simp [evI, odI, markVector, List.count_cons] <;> split_ifs <;> omega
  have hdeg : ∑ j, (evI i j + odI i j) = 2 := by
    have h := Auxiliary170.prod_pairs (fun j => Multiplicative.ofAdd (markVector [(0 : Fin (2*m)), i] j))
    exact (congrArg Multiplicative.toAdd h).symm.trans (sum_markVector _)
  have hiso' : ∀ j ∈ J, evI i j = 0 ∧ evI i (j+1) = 0 ∧ odI i j = 0 ∧ j+1 ∉ J := by
    intro j hj
    obtain ⟨hpos, he, hen, hj0, hjn0⟩ := hiso j hj
    have ne₁ : Auxiliary170.even j ≠ 0 := fun h => hj0 (Fin.ext (by have := congrArg Fin.val h; simpa [Auxiliary170.even] using this))
    have ne₂ : Auxiliary170.even (j+1) ≠ 0 := fun h => hjn0 (Fin.ext (by have := congrArg Fin.val h; simpa [Auxiliary170.even] using this))
    have ne₃ : Auxiliary170.odd j ≠ (0 : Fin (2*m)) := fun h => by have := congrArg Fin.val h; simp [Auxiliary170.odd] at this
    have hne : ∀ (h : j+1 ∈ J), False := by
      intro hjn
      have hc := Finset.card_le_one.mp hcard (j+1) hjn j hj
      have heq := add_left_cancel (show j+1 = j+0 by simpa using hc)
      have heqv := congrArg Fin.val heq
      simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at heqv
    have hne₁ : Auxiliary170.even j ≠ i := fun h => he (congrArg Fin.val h)
    have hne₂ : Auxiliary170.even (j+1) ≠ i := fun h => hen (congrArg Fin.val h)
    exact ⟨by simp [evI, markVector, Ne.symm ne₁, hne₁.symm],
      by simp [evI, markVector, Ne.symm ne₂, hne₂.symm],
      by have hnot : i ≠ Auxiliary170.odd j := fun h => by have := congrArg Fin.val h; simp [Auxiliary170.odd] at this; omega
         simp [odI, markVector, Ne.symm ne₃, hnot], hne⟩
  have hcut := hd L (by omega) T hhist β hb htime hT (evI i) (odI i) J test hbound
    (by rw [hdeg]; decide) (by rw [hdeg]; omega) (hcard.trans (by decide)) hiso' htest hone
  obtain ⟨hpbad, _, hdropcap, hdropbad⟩ := hcut
  have hdata : CoeffData L β D := by
    have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith only [hstop.1])
    obtain ⟨_,hvol,heq⟩ := hv L (by omega) T hhist.1 β hb htime hT 3 (by omega) (by omega)
    refine coefficient_data (Cr:=Cr) (Cv:=Cv) (Cd:=Cd) (V:=V) hL₁ hb hβ₀ hlam hlam₁ hD
      (by unfold D; linarith only [hCv,hCd,hV]) (by unfold D; linarith only [hCr,hCd,hV])
      (by unfold D; linarith only [hCr,hCv,hV]) (by unfold D; linarith only [hCr,hCv,hCd])
      (hsmall.2.trans (min_le_left ..)) ?_ (heq.trans_le (ENNReal.ofReal_le_ofReal hvol)) hpbad ?_ ?_
    · intro θ t ht A E
      exact (hz L (by omega) T hhist β hb htime hT (fun _ => t) (fun _ => ht)).1 θ 0 A E
    · intro θ hθ
      have hh := hrates L (by omega) T hhist β hb htime hT θ hθ
      have hr' := hh.2.2.1
      simp only [Real.toNNReal_coe] at hr'
      exact ⟨hh.2.1,hr'⟩
    · intro p q hpq
      exact (hvertex L (by omega) T hhist β hb htime hT p q hpq).2
  have htail' := (htail L (by omega) T hhist β hb htime hT).2.2 k hk
  have hG := ((hscale L (by omega) T hhist.1).2.2 β hb
    (by linarith only [htime,Auxiliary269.one_le_entryS0 hL₁]) hT).2.2.2.1
  have hwide' := makeWide hdata hξ hCw hCc hCt hg hG
    (hwide L (by omega) T hhist β hb htime hT).1
    (hcompression L (by omega) T hhist β hb htime hT).2
    (fun θ hθ => (htail'.2.1 θ hθ).2.2.1)
  simp only [apply_ite Complex.re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re,
    apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] at hdropcap hdropbad
  let wfull := Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β 0 test fa fb
  let wcap := Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β 0 test (clip (evI i)) gb
  let wgood := Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight L β 0 test ga gb
  have hle e j A : clip e j A ≤ Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullAt L β e j A := by dsimp [clip]; split_ifs <;> simp
  have hcap_le := Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight_mono L β test (clip (evI i)) gb fa fb (hle _) (hle _)
  have hgood_le := Auxiliary2984.TwoFrequencyMarkedCycleProfile.massWeight_mono L β test ga gb (clip (evI i)) gb
    (fun j A => by dsimp only [ga]; split_ifs <;> simp) (fun _ _ => le_rfl)
  have htot := Auxiliary2984.TwoFrequencyMarkedCycleProfile.total_full_weight L β (evI i) (odI i) test
  have hbase_eq := (Auxiliary170.fixed_trace hL₁ hb hstop.1 (evI i) (odI i) test htest (hbase'.1 0) (hbase'.2.1 0)).2.1
  rw [← htot] at hbase_eq
  change ENNReal.ofReal (alternatingCycleMeasure L β m (Auxiliary170.degrees (evI i) (odI i))
    (fun j n => test (Auxiliary170.half j) n)) - _ ≤ _ at hdropcap
  rw [hbase_eq, ENNReal.ofReal_toReal hfin.ne] at hdropcap
  have hdropcap' : (∑' A, wfull A) - (∑' A, wcap A) ≤ ENNReal.ofReal (Cd * lam) := by
    rw [show (∑' A, wcap A) = _ from Auxiliary2984.TwoFrequencyMarkedCycleProfile.total_weight L β test (clip (evI i)) gb]
    exact hdropcap
  have hdropbad' : (∑' A, wcap A) - (∑' A, wgood A) ≤ ENNReal.ofReal (Cd * lam ^ (1/100 : ℝ)) := by
    rw [show (∑' A, wcap A) = _ from Auxiliary2984.TwoFrequencyMarkedCycleProfile.total_weight L β test (clip (evI i)) gb,
      show (∑' A, wgood A) = _ from Auxiliary2984.TwoFrequencyMarkedCycleProfile.total_weight L β test ga gb]
    exact hdropbad
  have hfin_cap : (∑' A, wcap A) ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (tsum_le_tsum hcap_le)
  have happrox₁ := Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase_sub_le root i k wfull wcap hcap_le hfin.ne
  have happrox₂ := Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase_sub_le root i k wcap wgood hgood_le hfin_cap
  have hperturb₁ := happrox₁.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdropcap').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCd.le hlam.le)))
  have hperturb₂ := happrox₂.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdropbad').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCd.le (Real.rpow_nonneg hlam.le _))))
  have hle_ga : ∀ j A, ga j A ≤ fa j A := fun j A =>
    (by dsimp only [ga]; split_ifs <;> simp : ga j A ≤ clip (evI i) j A).trans (hle _ j A)
  have hclip_vadd e j (A : Finset Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) (z : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) : clip e j (z +ᵥ A) = clip e j A := by
    simp [clip, hI, normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  have hga_vadd j (A : Finset Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) (z : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Site) : ga j (z +ᵥ A) = ga j A := by
    simp [ga, good, hclip_vadd, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
  have hfin_good : (∑' A, wgood A) ≠ ⊤ := ne_top_of_le_ne_top hfin_cap (tsum_le_tsum hgood_le)
  obtain ⟨hgood_cont, hgood_eq⟩ := Auxiliary2984.TwoFrequencyMarkedCycleProfile.phaseWord_integral hL₁ hb hstop.1 i k (evI i) (odI i)
    test htest (hbase'.1 0) (hbase'.2.1 0) ga gb hle_ga (hle _) hga_vadd (hclip_vadd _) hfin_good
  let answer := ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)
  suffices hmodel : ‖(∫ p, Auxiliary2984.TwoFrequencyMarkedCycleProfile.phaseWord L β i k test ga gb p ∂nuMeasure L β) /
      (continuumC4 : ℂ) - answer‖ ≤ B * (ε + lam ^ (0.000002 : ℝ)) by
    rw [← hgood_eq] at hmodel
    have hsmall (q : ℝ) (hq : (0.000002 : ℝ) ≤ q) :
        Cd * lam ^ q ≤ Cd * (ε + lam ^ (0.000002 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hq).trans
        (le_add_of_nonneg_left hε)) hCd.le
    calc
      _ ≤ ‖Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase root i k wfull - Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase root i k wcap‖ +
          (‖Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase root i k wcap - Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase root i k wgood‖ +
            ‖Auxiliary2984.TwoFrequencyMarkedCycleProfile.wtPhase root i k wgood - answer‖) :=
        (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub ..) _)
      _ ≤ Cd * (ε + lam ^ (0.000002 : ℝ)) + (Cd * (ε + lam ^ (0.000002 : ℝ)) +
          B * (ε + lam ^ (0.000002 : ℝ))) := by
        exact add_le_add (hperturb₁.trans (by simpa only [Real.rpow_one] using hsmall 1 (by norm_num)))
          (add_le_add (hperturb₂.trans (hsmall (1/100) (by norm_num))) hmodel)
      _ = _ := (show ∀ x y z : ℝ, x*z+(x*z+y*z)=(2*x+y)*z from fun x y z => by ring) Cd B _
  have hpat : Pattern i test J :=
    ⟨hr,hi,hcard,htest,hiso,fun j hj => (hiso' j hj).2.2.2⟩
  have hpieces := pieces hdata hwide' hpat hdeg hone (hbase'.1 0) (hbase'.2.1 0)
    (hsmall.2.trans (min_le_right ..)) (inner_ball_in_chart hb hξ hlam hlam₁ hid)
    (k:=k) hk htail'.1 hCt.le
    (fun θ hθ => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htail'.2.1 θ hθ).2.2.1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htail'.2.1 θ hθ).2.2.2⟩)
    htail'.2.2 hε profile hp hme
  exact compare_model hξ hlam (inner_ball_in_chart hb hξ hlam hlam₁ hid) hi (k:=k) hk J profile hp
    _ hgood_cont hBq hBt hε (fun v hv => htailc i hi v hv J profile hp lam hlam) hpieces

end Z6
