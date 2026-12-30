module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import Z6.Assembly.PhiBounds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.EntryHistorySigmaFourthMoment
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3

/-! # Evaluation of the leading marked trace word -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2986.LeadingMarkedTraceWord

open Auxiliary2974.WideBallTraceWordExpansion Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary1208
open Auxiliary2974.UnmarkedRunFrequencyIntegral (ball_mass radius_measurable)

variable {L m : ℕ} [NeZero m] {β : ℝ≥0} {D P : ℝ} {q : ℕ}

private noncomputable abbrev unitMass :=
  (1 / ((2 * Real.pi) ^ 6 * continuumC4)) * (volume (Metric.closedBall (0 : Vec) 1)).toReal
private theorem unitMass_nonneg : 0 ≤ unitMass := by
  unfold unitMass continuumC4; positivity

private theorem continuum_mass (t : ℝ) (ht : 0 ≤ t) :
    omegaMeasure {z | ‖z‖ ≤ t} ≤ ENNReal.ofReal (unitMass * t^6) := by
  have h₀ : 0 ≤ 1 / ((2 * Real.pi) ^ 6 * continuumC4) := by unfold continuumC4; positivity
  rw [show {z : Vec | ‖z‖ ≤ t} = Metric.closedBall 0 t by ext; simp [Metric.mem_closedBall],
    omegaMeasure,smul_apply,smul_eq_mul,Measure.addHaar_closedBall' volume 0 ht,
    unitMass,ENNReal.ofReal_mul unitMass_nonneg,ENNReal.ofReal_mul h₀,
    ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)]
  simp only [Vec,finrank_euclideanSpace_fin]
  exact le_of_eq (by ac_rfl)

private noncomputable abbrev tailConst28 (m : ℕ) (D : ℝ) :=
  (allowance D ^ 4)^m * 12^(2*m) * 1 * 128 + (9:ℝ)^m * 12^(2*m) * unitMass * 128

private theorem Data.outer_integral (h : Data L β D P q) (R : Rows m)
    {p : Profiles m} (hp : R.ProfilesOK p) :
    let Ω := flowLambda L β ^ (-0.000001:ℝ)
    (∫⁻ θ in ball L β \ smallBall L β, ‖R.leading L β θ‖ₑ ∂nuMeasure L β) +
      (∫⁻ z in {z | Ω < ‖z‖}, ‖R.model p z‖ₑ ∂omegaMeasure) ≤
        ENNReal.ofReal (tailConst28 m D * Ω ^ (6 - 2*(power R:ℝ))) := by
  intro Ω
  have hΩ : 0 < Ω := Real.rpow_pos_of_pos h.hd _
  have hj := R.hJ
  have hr : 4*deg R + 1408 ≤ 2*m := R.hr
  have hk : 4 ≤ power R := by unfold power; omega
  have hn : power R ≤ 2*m := by unfold power; omega
  have hu := unitMass_nonneg
  rw [tailConst28,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · refine shells (nuMeasure L β) (fun θ => torusFreqNorm θ * corrLength L β)
      (Auxiliary386.freq_cont.measurable.mul_const _) zero_le_one
      (fun t ht => by rw [one_mul]; exact ball_mass h.hξ ht) hΩ (by positivity)
      hk hn _ ((radius_measurable ..).diff (radius_measurable ..)) _ ?_
    intro θ hθ
    refine ⟨lt_of_not_ge hθ.2,?_⟩
    rw [← ofReal_norm,one_div,← Auxiliary460.psi_eq]
    apply ENNReal.ofReal_le_ofReal
    simpa only [← Auxiliary727.psi_eq,F22.psiAtFrequency] using h.outer R hθ.1
  refine shells omegaMeasure norm measurable_norm hu continuum_mass hΩ (by positivity)
    hk hn _ (measurableSet_lt measurable_const measurable_norm) _ ?_
  intro z hz
  refine ⟨hz,?_⟩
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply ((model_bounds R.a R.b R.J p hp).2 z).trans
  rw [mul_comm]
  have hψ : 0 ≤ profilePsi z := by unfold profilePsi; positivity
  have hψ' : profilePsi z ≤ 1 := by
    unfold profilePsi
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hψ hψ' hn) (by positivity)

private theorem small_rate {d C : ℝ} (hd : 0 < d) (hc : 0 < C) (he : d ≤ C⁻¹ ^ 50000) :
    C * d ^ (0.00002:ℝ) ≤ 1 := by
  have h := Real.rpow_le_rpow hd.le he (by norm_num : (0:ℝ) ≤ 0.00002)
  rw [← Real.rpow_natCast_mul (inv_pos.mpr hc).le] at h
  norm_num only [Nat.cast_ofNat, show (50000:ℝ)*0.00002 = 1 by norm_num, Real.rpow_one] at h
  rw [show (0.00002:ℝ) = 1/50000 by norm_num]
  exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_inv_cancel₀ hc.ne')

private theorem entry_fourth (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (h : EntryHistory L δ M c₀ K K' T) :
    EntrySigmaFourthMoment (2 * (8 + 128 * |K 2|)) L := by
  intro b hb hlo hhi
  obtain ⟨hG, -, -, -, -, hrange, hmom, -⟩ := h.2 b hb hlo hhi
  apply sigma_fourth_bound hL hb hG hrange (abs_nonneg (K 2))
  exact (hmom 2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ corrLength L b ^ 4))

private theorem bound_const (m : ℕ) (D : ℝ) (hd : 0 < D) :
    ∃ C > (0:ℝ), D ≤ C ∧ maskConst m D ≤ C ∧ innerConst m D ≤ C ∧
      (allowance D ^ 4)^m ≤ C ∧ tailConst28 m D ≤ C ∧ 2*D^2 ≤ C := by
  let C := max D (max (maskConst m D) (max (innerConst m D)
    (max ((allowance D ^ 4)^m) (max (tailConst28 m D) (2*D^2)))))
  exact ⟨C,hd.trans_le (le_max_left ..),by simp [C,le_max_iff]⟩

end Auxiliary2986.LeadingMarkedTraceWord

open Auxiliary2986.LeadingMarkedTraceWord Auxiliary2975.AlternatingMarkedTraceProfiles
open Auxiliary2974.WideBallTraceWordExpansion (ball)

set_option linter.unusedVariables false in
theorem leading_marked_trace_word_alt_of_inputs
    (h_stopped_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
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
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
       |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ))
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_capped_cycle_excluded_even_shapes : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
    (h_even_cycle_trace_and_volume_truncation : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
    (m : ℕ) [NeZero m] (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let pF := ∑' A : Sh, if good A.val then 0 else prob A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        (∀ θ ∈ ball, (∑' A : Sh, if good A.val then 0 else prob A * ‖u θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₀ * Ω) * pF ^ (1 / 2 : ℝ)) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let H := fun θ j (A C : Sh) => mark (a j) A * lead θ j A C
          let HQ := fun θ j (A C : Sh) => if good A ∧ good C then H θ j A C else 0
          let main := fun θ => ∏ j, scalar θ (a j) *
            (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let h := 2 * m - n - 2 * J.card
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧ Summable (wordTerm (HQ θ)) ∧
            (∀ j ∈ J, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧ tr (H θ) = main θ) ∧
          (∫⁻ θ in ball, ‖tr (HQ θ) - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (59 / 200 - 7 / 128 - (n : ℝ) / 28800)) ∧
          (∫⁻ θ in innerBall, ‖main θ - (model (w θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * (ε + lam ^ (0.00002 : ℝ))) ∧
          (∀ θ ∈ ball \ innerBall, ‖main θ‖ ≤ C₀ * profilePsi (w θ) ^ h) ∧
          (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) +
              (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (C₀ * Ω₀ ^ (6 - 2 * (h : ℝ))) ∧
          (∀ θ ∈ innerBall, ∀ k : ℕ, k ≤ 2 →
            ‖scalar θ k - (∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * (Z A : ℂ) ^ k * u θ A)‖ ≤
              C₀ * lam ^ P) := by

  obtain ⟨τp,hτp,Hprof⟩ := h_stopped_cycle_attachment_profiles
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb,hτb,Hbad⟩ := h_capped_cycle_excluded_even_shapes
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τt,hτt,Htrace⟩ := h_even_cycle_trace_and_volume_truncation
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (min τp τb) τt,lt_min (lt_min hτp hτb) hτt,?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder
  obtain ⟨hpb,htτ⟩ := le_min_iff.mp hτ'
  obtain ⟨Cp,hCp,Np,hp⟩ := Hprof τe hτ (le_min_iff.mp hpb).1 Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder
  obtain ⟨B,hB,Nb,hb⟩ := Hbad τe hτ (le_min_iff.mp hpb).2 Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  -- Each isolated test has zero volume degrees at its two contacts.
  obtain ⟨_,_,htr⟩ := Htrace τe hτ htτ Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_,_,Nt,htest⟩ := htr (fun _ => 0) (fun _ => 0) (1/28800) P (by norm_num) hP
  obtain ⟨Cs,hCs,Ns,hs⟩ := h_scalar_fourier_profile_comparison
    δ M c₀ K K' hδ hc₀ hc₁ (2 * (8 + 128 * |K 2|))
  -- Only the scalar tail is truncated here. Take its moment from the
  -- stopped volume estimate directly, without a cycle-mass comparison.
  obtain ⟨q,hq⟩ := exists_nat_ge ((P+2)*28800)
  obtain ⟨V,hV,Nv,hv⟩ := Auxiliary1457.stoppedVolumeData (q+3) δ M c₀ K K' hc₀ hc₁
  let D := 4 + Cp + B + Cs + V
  have hd : 4 ≤ D := by unfold D; linarith
  have hd' : 0 < D := by linarith
  have hCpD : Cp ≤ D := by unfold D; linarith
  have hBD : B ≤ D := by unfold D; linarith
  have hCsD : Cs ≤ D := by unfold D; linarith
  have hVD : V ≤ D := by unfold D; linarith
  obtain ⟨Ne,he⟩ := Auxiliary269.exists_entryJ_small hc₀ (pow_pos (inv_pos.mpr hd') 50000)
  obtain ⟨C,hC,hDC,hMC,hIC,hOC,hTC,hVC⟩ := bound_const m D hd'
  refine ⟨C,hC,max (max (max Np Nb) Nt) (max (max Ns Nv) (max 1 Ne)),?_⟩
  intro L hL T H β hβ hstart hstop
  simp only [ge_iff_le,max_le_iff] at hL
  have hL1 : 1 ≤ L := hL.2.2.1
  obtain ⟨hhalf,hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ hstart hstop
  obtain ⟨-,hl,hξ,-⟩ := Auxiliary269.stopped_facts hL1 hβ hhalf
  have hle := hlam.trans (he L hL.2.2.2 hL1)
  have hl1 : flowLambda L β ≤ 1 :=
    hle.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))
  have hsmall := small_rate hl hd' hle
  have hwide : 1 ≤ wide L β :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have hS := hs L hL.2.1.1 T H.1 (entry_fourth hL1 H.1) β hβ hstart hstop
  have hV' := hv L hL.2.1.2 T H.1 β hβ hstart hstop
  have hP' := (hp L hL.1.1.1 T H β hβ hstart hstop).1
  have hprof θ (hθ : θ ∈ smallBall L β) := hP' θ (by
    rw [show -(1/1000000:ℝ) = -0.000001 by norm_num]
    exact le_trans hθ (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hle' : Cp * flowLambda L β ^ (2/100000:ℝ) ≤ D * rate L β := by
    rw [rate,show (0.00002:ℝ) = 2/100000 by norm_num]
    exact mul_le_mul_of_nonneg_right hCpD (by positivity)
  have h : Data L β D P q := by
    refine ⟨hL1,hβ,NNReal.coe_pos.mp (by linarith),hξ,hl,hl1,hd,by linarith,?_,?_,?_,?_,?_⟩
    · intro θ t ht A C'
      exact (htest L hL.1.2 T H β hβ hstart hstop (fun _ => t) (fun _ => ht)).1 θ 0 A C'
    · have hz := hprof 0 (by simp [smallBall,torusFreqNorm]; positivity)
      have he : (F22.operatorProfileError L β 0).toReal ≤ 1 :=
        (le_add_of_nonneg_left (by positivity)).trans
          (hz.2.2.2.2.1.trans (hle'.trans hsmall))
      exact (ENNReal.toReal_le_toReal hz.2.2.1.ne ENNReal.one_ne_top).mp (by rw [ENNReal.toReal_one]; exact he)
    · intro k hk
      obtain ⟨-,hz,heq⟩ := hV' (k+1) (by omega) (by omega)
      exact heq.trans_le (ENNReal.ofReal_le_ofReal (hz.trans hVD))
    · intro θ hθ
      have hh := hS θ (by
        rw [show -(1/128:ℝ) = -1/128 by ring]
        exact (max_le hwide hθ).trans
          (le_mul_of_one_le_left (zero_le_one.trans hwide) (by norm_num)))
      exact ⟨(div_le_div_of_nonneg_left (yp ..).le hCs hCsD).trans hh.2.2.2.1,
        hh.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCsD (yp ..).le)⟩
    · intro θ hθ
      have h₁ := hprof θ hθ
      refine ⟨?_,h₁.2.2.2.2.2.1.trans hle'⟩
      have h₂ := h₁.2.2.2.2.1.trans hle'
      simp only [Real.toNNReal_coe] at h₂
      refine le_trans ?_ h₂
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact le_add_of_nonneg_right (by positivity)
  constructor
  · intro θ hθ
    exact (h.excluded hθ).2.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDC (zero_le_one.trans hwide))) _)
  intro a b J test n hab hn hr hJ hsep ht hout ε p hε hpro happ
  let R : Rows m := ⟨a,b,J,test,hab,hn,hr,hJ,hsep,ht,hout⟩
  have hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ)) := by
    have h₀ := (hb L hL.1.1.2 T H β hβ hstart hstop a b J test hab hn hr hJ hsep ht hout).1
    exact h₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBD (by positivity)))
  have hpp : R.ProfilesOK p := hpro
  have haa : Approx R L β ε p := happ
  refine ⟨fun θ hθ => (trace_eval R hL1 hβ h.series hl (h.phi_pos hθ)).1,?_,?_,?_,?_,?_⟩
  · exact (h.mask_integral R hbad).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMC (by positivity)))
  · exact (h.inner_integral hP R hε hpp haa).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hIC
        (add_nonneg hε (Real.rpow_nonneg hl.le _))))
  · intro θ hθ
    exact (h.outer R hθ.1).trans (mul_le_mul_of_nonneg_right hOC
      (pow_nonneg (by unfold profilePsi; positivity) _))
  · exact (h.outer_integral R hpp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hTC (by positivity)))
  intro θ hθ k hk
  exact (h.tail (inside_wide hl hl1 hθ) hk).trans (mul_le_mul hVC
    (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)) (by positivity) hC.le)

end Z6
end
