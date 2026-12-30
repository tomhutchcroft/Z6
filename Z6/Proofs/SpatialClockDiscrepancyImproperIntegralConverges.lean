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
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux3

/-!
# Convergence of the weighted spatial clock discrepancy integral

The continuation supplies the standing history at the tolerance required by the block estimate.
-/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

/-- The fixed-rank entry package at a larger top rank gives the one at a smaller top rank. -/
private theorem aux36_fixedRank_mono {Cb ν γ c C : ℝ} {o r r' L : ℕ} (h : r ≤ r')
    (H : EntryFixedRank Cb r' ν γ c o C L) : EntryFixedRank Cb r ν γ c o C L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, h2, h3, h4, fun β hβ hs ht => ?_⟩
  obtain ⟨a, b, d⟩ := h5 β hβ hs ht
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hk1 hk2
    exact a k hk1 (hk2.trans h)
  · refine ⟨b.1, fun r _ h2 h3 => b.2 r h2 (h3.trans h)⟩
  · intro n _ hn
    exact d n (hn.trans h)

/-- The convergence proof uses continuation_supplies_spatial_transport_windows and
stopped_spatial_clock_admissible_block_bound at the supplied order. -/
theorem spatial_clock_discrepancy_improper_integral_converges_of_inputs
    (h_stopped_spatial_clock_admissible_block_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ)
        (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cboundary : ℝ) (q : ℕ) (_hq : IsClockCutOrder q) (ℓ₀ : ℝ) (_hℓ₀ : 0 < ℓ₀)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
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
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
        ell ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
          volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L)| ≤
            C * ell * (m : ℝ) ^ (-(2 : ℤ)) + clockAdmissibleError terms m (flowLambda L βs))
    (h_clock_coupling_halving_partition :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T →
        let lamStar := flowLambda L β₀
        0 < lamStar ∧
        ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
          b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
          ∀ i : Fin n,
            let s := b i.castSucc
            let t := b i.succ
            let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
            flowLambda L s = level ∧ level / 2 ≤ flowLambda L t ∧
            (i.val + 1 < n → flowLambda L t = level / 2) ∧
            IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
              volume (s : ℝ) (t : ℝ) ∧
            F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
              Real.log 2 / 10)
    (h_clock_sublinear_filter_order_summability :
      ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1),
    ∃ C_a > (0 : ℝ), ∀ mBase : ℕ, 1 ≤ mBase →
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, (m j : ℝ)⁻¹) ≤ (mBase : ℝ)⁻¹ ∧
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
      Summable (fun j => (m j : ℝ) ^ (-2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-2 : ℝ) ∧
      ∀ terms : List ClockErrorTerm,
        (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
        Tendsto (fun x : ℝ => ∑' j : ℕ,
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0))
    (h_continuation_supplies_spatial_transport_windows :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
        (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
          (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jx : ℝ, Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
        (spatialClockDiscrepancy L)) atTop (𝓝 Jx) := by
  classical
  intro hProfile
  have hq : IsClockCutOrder 2702 := ⟨by decide, by norm_num, by norm_num⟩
  have hcont := h_continuation_supplies_spatial_transport_windows δ Bbar hδ hδ₁ hBbar
    2702 hq {max 2 rankFloor} ∅ (by simp) (by simp)
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, -, -, K, K', hcont⟩ := hcont
  have hℓ₀ : 0 < Real.log 2 / 10 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  -- The block estimate fixes the upper tolerance before continuation chooses its entry data.
  obtain ⟨τe₀, hτe₀, hblock⟩ :=
    h_stopped_spatial_clock_admissible_block_bound Cb CopAbs δ c₀ Ce K K' hδ₁ hc₀ hc₀₁
      Cboundary 2702 hq (Real.log 2 / 10) hℓ₀ 1 1 1 1 1 (4 * Bbar)
  obtain ⟨rankMax, hrk, -, -, γ, -, ce, -, Cfixed, -, c, cScalar, -, -, horders⟩ :=
    hcont 1 1 τe₀ 1 1 1 one_pos one_pos hτe₀ one_pos one_pos one_pos
  obtain ⟨r1, a1, r2, a2, -, -, -, -, hradii⟩ :=
    horders momentOrder 0 0 0 profileOrder hProfile Klook hKlook
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cvol, Csp, Ccyc, Cscalar, -, -, -, -, L₁, -, hfull⟩ :=
    hradii r1 a1 r2 a2 le_rfl le_rfl le_rfl le_rfl
  obtain ⟨_powers, hblockAtTolerance⟩ := hblock τe₀ hτe₀ le_rfl γ ce Cfixed
  obtain ⟨C, hC, terms, -, hnn, L₂, -, hblk⟩ :=
    hblockAtTolerance Klook 0 0 0 r1 a1 r2 a2 cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hProfile
  obtain ⟨L₃, -, hhalv⟩ := h_clock_coupling_halving_partition δ (4 * Bbar) c₀ K K' hc₀ hc₀₁
  obtain ⟨_Ca, -, hsub⟩ := h_clock_sublinear_filter_order_summability (5 / 6) (by norm_num)
    (by norm_num)
  let m₀ : ℕ := 3 * 2702 + 10
  have hm₀ : 1 ≤ m₀ := by norm_num [m₀]
  obtain ⟨-, -, -, hs2, -, hsE⟩ := hsub m₀ hm₀
  have hmbase : ∀ j : ℕ, m₀ ≤ ⌈(m₀ : ℝ) * ((j : ℝ) + 1) ^ (5 / 6 : ℝ)⌉₊ := by
    intro j
    have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (5 / 6 : ℝ) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by norm_num)
    have h2 : (m₀ : ℝ) ≤ (m₀ : ℝ) * ((j : ℝ) + 1) ^ (5 / 6 : ℝ) := by
      have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      nlinarith
    exact Nat.cast_le.1 (h2.trans (Nat.le_ceil _))
  refine ⟨max (max L₁ L₂) (max L₃ 1), le_trans (le_max_right L₃ 1) (le_max_right _ _),
    fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right L₃ 1) (le_trans (le_max_right _ _) hL)
  have hLf : L₁ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hLb : L₂ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hLh : L₃ ≤ L := le_trans (le_max_left L₃ 1) (le_trans (le_max_right _ _) hL)
  have hmax : max 2 (4 * Bbar) = 4 * Bbar := max_eq_right (by linarith)
  have hF : ∀ T : ℝ, entryS0 L ≤ T →
      EntryStanding L δ (4 * Bbar) c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile Cmark
        Cform CI Cweak τe₀ r1 a1 1 1 1 1 1 0 0 0 r2 a2 cut Ccut Cpair Ctail Cpiv Csrc Crow
        Csplit Cenv ∧
      ClockStoppedBounds L δ (4 * Bbar) (entryS0 L) T ∧ EntryStrictVariance Ce L ∧
      EntryPositiveLosses L ∧
      EntryFixedRank Cboundary (clockMaxRank 2702) (1 / 2) γ ce 1 Cfixed L := by
    intro T hT
    obtain ⟨hFull, hCS, -⟩ := hfull L hLf T hT
    obtain ⟨hEH, hG, hEnergy, hWeak, -, hOp, hThreshold, hRows, -, hSV, hPL, hCP, hFR⟩ := hFull
    exact ⟨⟨hEH, hG, hEnergy, hWeak, hOp, hThreshold, hRows, hCP⟩, hCS, hSV, hPL,
      aux36_fixedRank_mono ((le_max_left _ _).trans hrk) hFR⟩
  have hwin : ∀ T : ℝ, entryS0 L ≤ T → ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
      0 < flowLambda L x ∧ 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro T hT x hx0 hxc hs hxT
    obtain ⟨-, hCS, rB, hrB, -⟩ := hfull L hLf T hT
    have hxe : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hb := hrB x.toNNReal (by rw [← ENNReal.ofReal_coe_nnreal, hxe]; exact hxc)
      (by rw [hxe]; exact ⟨hs, hxT⟩)
    obtain ⟨hlam, -⟩ := hb
    rw [hxe] at hlam
    obtain ⟨-, -, -, hpb⟩ := hCS.1
    obtain ⟨-, -, hdl, -⟩ := hpb x hx0 hxc hs hxT
    have hδ' : δ ≤ 1 / 100000 := by norm_num at hδ₁ ⊢; linarith
    have h1 : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ -10 := by
      linarith [(abs_le.1 hdl).2]
    rw [div_le_iff₀ (by positivity)] at h1
    exact ⟨hlam, by linarith⟩
  have hH : Auxiliary774.Ctx L terms C m₀
      (fun j => ⌈(m₀ : ℝ) * ((j : ℝ) + 1) ^ (5 / 6 : ℝ)⌉₊) :=
    { hL := hL1
      hC := hC
      hnn := hnn
      hm := hmbase
      hsum2 := hs2
      hsumE := fun x hx => ((hsE terms).1 x hx)
      hwin := hwin
      hpart := fun T hT β₀ βt h1 h2 h3 h4 => by
        obtain ⟨hStanding, hCS, -⟩ := hF T hT
        have hHistory : EntryHistory L δ (4 * Bbar) c₀ K K' T := hStanding.1
        exact hhalv L hLh T (by rwa [hmax]) hCS β₀ βt h1 h2 h3 h4
      hblk := fun T hT βs βt h1 h2 h3 h4 h5 => by
        obtain ⟨hStanding, hCS, hSV, hPL, hFR⟩ := hF T hT
        exact hblk L hLb T (by rwa [hmax]) hCS hSV hPL hFR βs βt h1 h2 h3 h4 h5 }
  exact Auxiliary774.final_of_ctx hH

end Z6
