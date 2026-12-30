module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature

/-!
# Spatial source curvature at positive profile order

We use its finite-cut lemmas for the polynomial terms and tested remainder, passing the same
positive profile order to both stopped estimates.
-/
public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace
namespace Z6
open Auxiliary752

set_option linter.unusedVariables false in
theorem stopped_spatial_clock_source_finite_cut_curvature_of_inputs_v2
    (h_stopped_adjacent_untested_spatial_cycle_profiles_and_loss :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (spatialRanks : Finset ℕ) (hranks : ∀ R ∈ spatialRanks, 2 ≤ R) (Cboundary : ℝ) (rankMax : ℕ)
    (hMax : max 2700 (spatialRanks.sup id) ≤ rankMax) (hEven : Even rankMax)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary rankMax (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
        let ξ := corrLength L β
        0 < ξ ∧ ∀ (R : ℕ) [NeZero R] (hR : R ∈ spatialRanks),
          let i : Fin R := ⟨1, by have h := hranks R hR; omega⟩
          let profile := twoFrequencyCycleProfile R (hranks R hR)
          let test := phasedCycleSum L β R i
          0 < cycleUnitU L β R ∧ ContDiffAt ℝ 2 test 0 ∧ ContDiffAt ℝ 2 profile 0 ∧
          |spatialCycleCoeff L β R i + Laplacian.laplacian profile 0| ≤ C * flowLambda L β ^ c ∧
          (Even R → 2700 ≤ R → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            ‖test (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) - (profile w : ℂ)‖ ≤
              C * flowLambda L β ^ c))
    (h_stopped_tested_spatial_cycle_curvature_approximation :
      set_option backward.proofsInPublic true in
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let g := ContactGraph.cycle (R / 2)
        let i₀ : Fin g.n := ⟨0, by
          change 0 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        have i₁ : Fin g.n := ⟨g.n - 1, by have hi := i₀.isLt; omega⟩
        let pos : Fin g.n := ⟨3, by
          change 3 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let marks := markVector [i₀, i₁]
        let N (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
          pivotalDist (η pos) (ℓ ((finRotate (2 * (R / 2))).symm pos)).2 (ℓ pos).1
        let F (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) : LabelledTest g marks :=
          fun η _ ℓ v => ENNReal.ofReal (part
            ((clockTest (clockScale L β) z (N η ℓ) : ℝ) *
              (∑ s : Fin (marks i₀), ∑ t : Fin (marks i₁),
                F16.latticePhase k (v i₁ t - v i₀ s))))
        let value (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) :=
          exposureG L β g i₀ marks (F k z part)
        let genuine (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)) :=
          ((value k z Complex.re - value k z (fun u => -u.re) : ℝ) : ℂ) +
            Complex.I * ((value k z Complex.im - value k z (fun u => -u.im) : ℝ) : ℂ)
        let mass := exposureSum L β g i₀
          (fun cfg A => (∀ i, (A i : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
          (fun cfg _ _ => cfg none) marks (fun _ _ _ _ => 1)
        let ξ := corrLength L β
        0 < ξ ∧ 0 < xiSqReal L β ∧ 0 < flowLambda L β ∧ 1 ≤ clockScale L β ∧
        0 < exposureUnit L β g marks ∧ mass < ⊤ ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let integrand (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
          let S := 2 * ∫ r, integrand r ∂clockRadialMeasure
          Integrable integrand clockRadialMeasure ∧ ContDiffAt ℝ 2 (genuine z) 0 ∧
          ‖-Laplacian.laplacian (genuine z) 0 / (xiSqReal L β : ℂ) - (S : ℂ)‖ ≤
            C * flowLambda L β ^ c)
    (h_clock_switching_and_geometric_cuts :
      (∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))) ∧
    (∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n → ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
      let R (q h : ℕ) :=
        (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
          clockTest n z (((Finset.range N).filter fun i =>
            i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
      clockTest n z N =
        (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
          (-z) ^ q * R q h ∧
      (∀ g ≤ q, R q h = R q g) ∧
      ∀ h' ≤ q + 1, R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h'))
    (h_continuum_clock_cycle_profile_curvature_and_derivatives :
      open scoped ContDiff in
      ∀ (R : ℕ) (hR : 2 ≤ R),
    let S (z : ℝ) (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∃ hz : F22.IsRadialClockParameter z,
        let f (w : EuclideanSpace ℝ (Fin 6)) := testedTwoFrequencyCycleProfile R hR w z hz
        Integrable (S z) clockRadialMeasure ∧ ContDiff ℝ ∞ f ∧
        -Laplacian.laplacian f 0 = 2 * ∫ r, S z r ∂clockRadialMeasure) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ hz : F22.IsRadialClockParameter z, ∀ w : EuclideanSpace ℝ (Fin 6),
      ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C) ∧
    (let f := twoFrequencyCycleProfile 2 (by omega)
     ContDiffAt ℝ 2 f 0 ∧ -Laplacian.laplacian f 0 = 2 * cycleConst 2 + 2 * cycleConst 4 ∧
       -Laplacian.laplacian f 0 = 11 / 5))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let kernel (m : ℕ) (z : ℝ) (r : ℝ) :=
          (r ^ (m - 2) + r ^ m) * clockRadialKernel z r
        let S (m : ℕ) (z : ℝ) := 2 * ∫ r, kernel m z r ∂clockRadialMeasure
        let sourceProfile (z : ℝ) (r : ℝ) := (r + r ^ 3) * clockRadialKernel z r
        0 < xiSqReal L β ∧ 0 < flowLambda L β ∧ 1 ≤ clockScale L β ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          Integrable (sourceProfile z) clockRadialMeasure ∧
          Integrable (fun p : ℕ × ℕ × Site => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖)
            (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β test) 0 ∧
          (∀ i < R - 3, Integrable (kernel (3 + i) 0) clockRadialMeasure) ∧
          Integrable (kernel R z) clockRadialMeasure ∧
          let cut := (∑ i ∈ Finset.range (R - 3), (-z) ^ i * S (3 + i) 0) +
            (-z) ^ (R - 3) * S R z
          cut = (2 * ∫ r, sourceProfile z r ∂clockRadialMeasure) ∧
          ‖clockSpatialSource L β test - (cut : ℂ)‖ ≤ C * flowLambda L β ^ c := by
  intro M_B
  let ranks := Finset.Icc 3 (q+4)
  have hr (i) (hi : i ∈ ranks) : 2 ≤ i := le_trans (by decide : 2 ≤ 3) (Finset.mem_Icc.mp hi).1
  have hq' := hq.2.1
  have hRank : max 2700 (ranks.sup id) ≤ clockMaxRank q := by
    unfold clockMaxRank
    refine max_le (by omega) (Finset.sup_le fun i hi => ?_)
    exact (Finset.mem_Icc.mp hi).2.trans (by omega)
  obtain ⟨j,hj⟩ := hq.1
  have hEven : Even (clockMaxRank q) := ⟨3*j+4, by unfold clockMaxRank; omega⟩
  obtain ⟨τP, hτP, hP⟩ :=
    h_stopped_adjacent_untested_spatial_cycle_profiles_and_loss Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      ranks hr Cboundary (clockMaxRank q) hRank hEven rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τS, hτS, hS⟩ :=
    h_stopped_tested_spatial_cycle_curvature_approximation Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τP τS, lt_min hτP hτS, ?_⟩
  intro τe hτ hτle earlyCut earlyErr Cfixed
  obtain ⟨cP, hcP, hP'⟩ := hP τe hτ (le_min_iff.mp hτle).1 earlyCut earlyErr Cfixed
  obtain ⟨cS, hcS, hS'⟩ := hS τe hτ (le_min_iff.mp hτle).2 earlyCut earlyErr Cfixed
  refine ⟨min cP cS, lt_min hcP hcS, ?_⟩
  intro Klook rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
    Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hOrder
  obtain ⟨CP, hCP, LP, hLP, hLoss⟩ :=
    hP' Klook profileOrder rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop
      Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hOrder
  obtain ⟨CS, hCS, LS, _, hSource⟩ :=
    hS' Klook rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
      Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hOrder
  refine ⟨((q+1:ℕ):ℝ)*CP + CS, by positivity, max (max LP LS) ⌈c₀⁻¹⌉₊, by omega, ?_⟩
  intro L hL T hEntry hStop hVar hPos hFixed β hβ hs ht
  have hL' : 1 ≤ L := by omega
  have hb : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (Auxiliary269.lambda_le_of_stopped hL' hEntry.1 hβ hs ht).1)
  obtain ⟨_,_,_,_,_,_,hprofiles⟩ := hLoss L (by omega) T hEntry hStop hFixed β hβ hs ht
  obtain ⟨_,hξ,hlam,hn,_,_,htest⟩ := hSource L (by omega) T hEntry hStop hVar hPos hFixed β hβ hs ht
  have hu := (hprofiles 3 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have hprof := h_continuum_clock_cycle_profile_curvature_and_derivatives
  let aux36_kernel (m : ℕ) (z r : ℝ) := (r ^ (m - 2) + r ^ m) * clockRadialKernel z r
  have hi (i : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (1/2)) :
      Integrable (aux36_kernel (i+3) z) clockRadialMeasure :=
    ((hprof (i+3) (by omega)).1 z hz).choose_spec.1
  have hz0 : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  have hp (i : ℕ) (hi' : i < q+1) :
      Good (xiSqReal L β) (Φ L β (poly (clockScale L β) i)) (Auxiliary752.S (i+3) 0) (CP * flowLambda L β ^ cP) := by
    obtain ⟨_,hd,_,ha,_⟩ := hprofiles (i+3) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨h0,_,_,hval⟩ := (hprof (i+3) (by omega)).1 0 hz0
    have he : (fun w => testedTwoFrequencyCycleProfile (i+3) (by omega) w (0:ℝ) h0) =
        twoFrequencyCycleProfile (i+3) (by omega) := by
      funext w; simp [testedTwoFrequencyCycleProfile,twoFrequencyCycleProfile]
    change -Laplacian.laplacian (fun w => testedTwoFrequencyCycleProfile (i+3) (by omega) w (0:ℝ) h0) 0 =
      Auxiliary752.S (i+3) 0 at hval
    rw [he] at hval
    apply polynomial hL' hb hβ (zero_lt_one.trans_le hn) hu i _ _ hd
    rw [← hval,sub_neg_eq_add]; exact ha
  refine ⟨hξ,hlam,hn,fun z hz => ?_⟩
  obtain ⟨hR,hd,ha⟩ := htest z hz
  have hm : 3 < 2 * ((q+4)/2) := by omega
  have hg : Good (xiSqReal L β) (gen L β (2 * ((q+4)/2)) hm (clockTest (clockScale L β) z))
      (Auxiliary752.S (q+4) z) (CS * flowLambda L β ^ cS) := ⟨hd,ha⟩
  obtain ⟨hint,hg'⟩ := finish hL' hb hβ hn hu (d:=q+1) (by omega) _ hm (by omega) z hz _ _ hp hg
    (fun N => (h_clock_switching_and_geometric_cuts.2 _ z (zero_lt_one.trans_le hn)
      ⟨hz.1,by linarith [hz.2]⟩ N (q+1) 2 (by omega) (by omega)).1)
  have h3 : aux36_kernel 3 z = fun r : ℝ => (r+r^3) * clockRadialKernel z r := by
    funext r; norm_num [aux36_kernel]
  have h3i := hi 0 z hz
  change Integrable (aux36_kernel 3 z) _ at h3i
  rw [h3] at h3i
  refine ⟨h3i,hint,hg'.1,fun i _ => ?_,hR,?_,?_⟩
  · rw [Nat.add_comm 3 i]; exact hi i 0 hz0
  · have he := radial z hz.1 (fun i => hi i 0 hz0) (fun i => hi i z hz) (q+1)
    rw [show Auxiliary752.S 3 z = _ from congrArg (fun f => 2 * ∫ r, f r ∂clockRadialMeasure) h3] at he
    simp only [Nat.add_comm 3]
    exact he
  · have hlam1 := (Auxiliary242.lambda_le_one hL' (by omega) hEntry.1 hβ hs ht).2
    simp only [Nat.add_comm 3]
    refine hg'.2.trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (min_le_left _ _)) hCP.le) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (min_le_right _ _)) hCS.le)

end Z6
