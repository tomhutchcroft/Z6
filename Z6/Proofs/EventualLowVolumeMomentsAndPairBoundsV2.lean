module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolutionAux
import Z6.Evolution.StoppedRefinedPairVolumeMomentBoundAux
import all Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
import all Z6.Evolution.FutureSeedMomentRemainderPairs
import all Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import all Z6.Proofs.EventualLowVolumeMomentsAndPairBoundsAux

/-!
# Low moments and refined pair estimates at fixed range

Only a fixed list of low orders is needed at entry. The order-dependent smallness conditions are
imposed on terminal coupling after fixing the range.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology Classical ComplexConjugate

namespace Z6

open Auxiliary1348 Auxiliary73 Auxiliary67

set_option linter.unusedVariables false in
/-- The low-order improvement includes k = 3. The single future mark and the two-ended estimates use
the earlier time and pair-law normalization of base:moments, with the new fixed-range lookback. -/
theorem eventual_low_volume_moments_and_pair_bounds_of_inputs_v2
    (h_eventual_crude_volume_moment_bounds :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₁ : ℝ, ∃ C > (0 : ℝ),
      let Site := Fin 6 → ℤ
      let z (b : ℝ≥0) (k : ℕ) :=
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let E (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
      let U (b c : ℝ≥0) (i : ℕ) (A : Finset Site) :=
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) *
          ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a : Set Site).encard : ℝ≥0∞)) ^ (i + 1)
            ∂((percolationMeasure L c).prod (percolationMeasure L (c - b)))
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ, volumeMoment L β k < ⊤) ∧
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₁ ≤ flowTime L βt →
        let d := flowLambda L βt
        let h := 10 * ((n : ℝ) + 2) * Real.log (1 / d)
        ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - h ∧ chiReal L βs = d ^ (10 * (n + 2)) * chiReal L βt ∧
          0 < d ∧ 0 < flowG L βs ∧ 0 < flowG L βt ∧
          let G := flowG L βs
          let Z (b : ℝ≥0) (A : Set Site) := ENNReal.ofReal (normalizedVolume L b A)
          (∀ i ≤ n, ∀ A : Finset Site, A.Nonempty →
            U βs βt i A ≤ ENNReal.ofReal
              (C / G * z βt (i + 1) + C * d ^ (10 * (n + 2)) / G ^ (2 * i + 2) *
                (1 + normalizedVolume L βs A ^ i))) ∧
          (∀ i ≤ n, ∀ j ≤ n,
            E βt (fun A B => Z βt A ^ i * Z βt B ^ j) ≤
              ENNReal.ofReal (G / flowG L βt) *
                E βs (fun A B => finLift (U βs βt i) A * finLift (U βs βt j) B)) ∧
          (∀ i ≤ n, E βt (fun A _ => Z βt A ^ i) ≤
            ENNReal.ofReal ((1 + C * (1 + h) * Real.sqrt (d / G ^ 3)) * z βt (i + 1) + C * d)) ∧
          (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
            E βt (fun A B => Z βt A ^ i * Z βt B ^ j) ≤
              ENNReal.ofReal (C / G * z βt (i + 1) * z βt (j + 1) + C * d)) ∧
          z βt 1 = 1 ∧ (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
            z βt k ≤ C / G ^ (k - 2) ∧ z βt k ≤ C / flowG L βt ^ (k - 2)))
    (h_stopped_low_normalized_volume_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 3 ≤ k → k ≤ 6 → z βt k ≤ C)
    (h_normalized_volume_moment_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k),
  let Site := Fin 6 → ℤ
  let z := fun (b : ℝ≥0) k =>
    (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
  let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  let moment := fun b i j =>
    E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
      (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
  (∀ i : ℕ, i ∈ Finset.Icc 1 k → moment β (i - 1) (k - i) < ⊤) ∧
  DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) (β : ℝ) ∧
  timeDeriv L (fun b : ℝ => z b.toNNReal k) β +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * z β k =
    (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment β (i - 1) (k - i)).toReal) / 2)
    (h_stopped_single_future_volume_mark_evolution : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let D := fun (b c : ℝ≥0) => (seedSpatialMoment L b c 0)
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) *
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal * f (later A q) ∂seedLaw b c
        let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 2 A - 1 +
          2 * normalizedVolume L b (A : Set Site) * (attachRate L b 1 A - 1))
        let U1 := fun c A => (U βs c 1 A).toReal
        let D0 := fun c A => (D βs c A).toReal
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt →
          (∀ A : Finset Site, A.Nonempty →
            U βs βl 1 A < ⊤ ∧
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal * err βl (later A q))
              (seedLaw βs βl) ∧
            HasDerivWithinAt (fun b : ℝ => U1 b.toNNReal A)
              (flowG L βl * chiReal L βl *
                (D0 βl A + P βs βl (err βl) A - (1 + vRate L βl) * U1 βl A))
              (Set.Ici (βs : ℝ)) (βl : ℝ)) ∧
          eLpNorm (fun q => finLift (P βs βl (err βl)) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * Real.sqrt d)) ∧
        eLpNorm (fun q => finLift (fun A => U1 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
        eLpNorm (fun q => finLift (fun A => D0 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (C * (1 + h) * Real.sqrt d))
    (h_stopped_refined_pair_volume_moment_bound : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        let G := flowG L βs
        let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
        E βs (fun A _ => finLift (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
        ∀ (i j : ℕ), i < n → j ≤ 1 →
          moment βt i j ≤ ENNReal.ofReal ((1 + C * err) * z βt (i + 1) + C * d) ∧
          moment βt i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z βt (i + 1) + C * d))
    (h_occupation_continuation_and_operator_limit : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ T ≥ entryS0 L,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T →
          flowB L β ≤ M / 2 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
      ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
          ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
            F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₂ : ℝ, ∃ C > (0 : ℝ),
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₂ ≤ flowTime L βt →
        let Site := Fin 6 → ℤ
        let z (k : ℕ) := (volumeMoment L βt k).toReal / (chiReal L βt * zetaReal L βt ^ (k - 1))
        let d := flowLambda L βt
        let h := 10 * ((n : ℝ) + 2) * Real.log (1 / d)
        (∀ k : ℕ, 3 ≤ k → k ≤ 6 → volumeMoment L βt k < ⊤ ∧ z k ≤ C) ∧
        ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - h ∧ 0 < flowG L βs ∧
          let G := flowG L βs
          let U₁ (A : Finset Site) :=
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) *
              ENNReal.ofReal (zetaReal L βt)) *
              ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a : Set Site).encard : ℝ≥0∞)) ^ 2
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))
          let E (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
          let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
          (∀ A : Finset Site, A.Nonempty → U₁ A < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤) ∧
          eLpNorm (fun q => finLift (fun A => (U₁ A).toReal - 1) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
          eLpNorm (fun q => finLift (fun A => (seedSpatialMoment L βs βt 0 A).toReal - 1) q.1)
            1 (rootedLaw L βs) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
          E βs (fun A _ => finLift
            (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
          ∀ i j : ℕ, i ≤ n → j ≤ 1 →
            let m := E βt (fun A B => ENNReal.ofReal (normalizedVolume L βt A) ^ i *
              ENNReal.ofReal (normalizedVolume L βt B) ^ j)
            m ≤ ENNReal.ofReal ((1 + C * err) * z (i + 1) + C * d) ∧
            m ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z (i + 1) + C * d) := by
  -- The stopped single-mark and pair statements have order-dependent range
  -- thresholds. Use their local proofs instead. The low-order input already
  -- incorporates the normalized moment equation.
  clear h_normalized_volume_moment_evolution h_stopped_single_future_volume_mark_evolution
    h_stopped_refined_pair_volume_moment_bound
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, _, _, K, K', H₁⟩ :=
    h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl
      (by norm_num) 1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨rankMax, _, _, _, γ, ce, _, _, H₂⟩ :=
    H₁ 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r₁, a₁, r₂, a₂, _, _, _, _, H₃⟩ := H₂ 0 0 0 0 1 le_rfl (0 : ℝ) le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, _, Cmom, _, L₀, hL₀, H₄⟩ :=
    H₃ r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨L₁, crude⟩ := h_eventual_crude_volume_moment_bounds
  obtain ⟨B, hB, L₂, low⟩ := h_stopped_low_normalized_volume_moments 1e-8 (4*2) c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, _, _, _, _, _, _, L₃, scales⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos 1e-8 (4*2) c₀ K K' hc₀ hc₀₁
  refine ⟨max (max L₀ L₁) (max L₂ L₃), ?_⟩
  intro L hL n
  simp only [max_le_iff] at hL
  have hL₁ : 1 ≤ L := hL₀.trans hL.1.1
  obtain ⟨_, histories, _, limit⟩ := H₄ L hL.1.1
  obtain ⟨t₁, S, hS, hall⟩ := crude L hL.1.2 n
  let W := 10 * ((n : ℝ)+2)
  have hW : 1 ≤ W := by unfold W; linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨r, hr, hsmall⟩ := small_window_ratio (80*W)
  obtain ⟨T, hT, hlate⟩ := limit 0 le_rfl (min r (1/100)) (by positivity)
  let J := max 1 (2/c)
  let H := 1 + S + ∑ k ∈ Finset.range (n+1), (treeConst k : ℝ)
  let Cr := (3*H^2)^2 * J^(8*(n+1)+5) * (1 + (treeConst (2*(n+1)) : ℝ))
  let Cm := Auxiliary1189.finalConst B
  have hm : 0 ≤ Cm := by unfold Cm Auxiliary1189.finalConst Auxiliary1189.errConst; positivity
  let D := coeff S Cm Cr
  let C := max (max B Cm) (max D (D * errCoeff W c))
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hmC : Cm ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max T t₁, C, hB.trans_le hBC, ?_⟩
  intro t ht htime Site z d h
  obtain ⟨hTt, ht₁⟩ := max_le_iff.mp htime
  have he := hT.trans hTt
  have hist := (histories _ he).1.1
  have hlow := low L hL.2.1 _ hist
  refine ⟨fun k hk hk' => ⟨hall.1 t ht k, (hlow t ht he le_rfl k hk hk').trans hBC⟩, ?_⟩
  obtain ⟨s, hst, hs, hsTime, _, hd, hG, hGt, hu, hp, _, _, hz₁, _⟩ := hall.2 t ht ht₁
  refine ⟨s, hst, hs, hsTime, hG, ?_⟩
  intro G U₁ E err
  have hsc := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hh : flowTime L t - flowTime L s = h := by linarith only [show flowTime L s = flowTime L t - h from hsTime]
  have hpos : 0 ≤ h := hh ▸ sub_nonneg.mpr (Auxiliary1189.time_mono hst ht)
  have hd' : d < min r (1/100) := by
    linarith only [(hlate t ht hTt).1, le_abs_self d, abs_nonneg (uRate L t), abs_nonneg (vRate L t)]
  obtain ⟨hdr, hd₂⟩ := lt_min_iff.mp hd'
  have hd₁ : d ≤ 1 := by linarith only [hd₂]
  have hdh : 80*d*h ≤ 1 := by
    change 80*d*(W*Real.log (1/d)) ≤ 1
    linarith only [(abs_lt.mp (hsmall d hd hdr)).2]
  obtain ⟨hlam, hratio⟩ := fixed_window hL₁ hist hst ht hs le_rfl (by rw [hh]; exact hdh)
  rw [hh] at hratio
  obtain ⟨_, rates, scale⟩ := scales L hL.2.2 _ hist
  have half := half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)
  obtain ⟨hfin, hmark, hsp, hη⟩ := mark_bounds hL₁ hst ht hist hh hd hd₂.le hB (by
    intro b hsb hbt
    have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
    have hb₀ := hs.trans (Auxiliary1189.time_mono hsb hb)
    have hbT := Auxiliary1189.time_mono hbt ht
    exact ⟨(scale b hb (half.trans hb₀) hbT).1, half.trans hb₀, hlam b hsb hbt,
      hlow b hb hb₀ hbT 3 le_rfl (by decide)⟩)
  have hU₁ : U₁ = seedU L s t 1 := by funext A; simp only [U₁, seedU, pow_one]; rfl
  rw [hU₁]
  refine ⟨hfin, hmark.trans (ENNReal.ofReal_le_ofReal ?_), hsp.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · gcongr
  · gcongr
  obtain ⟨ht₀, _, _, hscale, hVt, _⟩ := scale t ht (half.trans he) le_rfl
  obtain ⟨hs₀, _, _, _, hVs, _⟩ := scale s hsc (half.trans hs) (Auxiliary1189.time_mono hst ht)
  have hmono := ((rates t ht he le_rfl).2.2.1 s hst hs).1
  have hv := (hist.1.2.2.2 _ t.2 (by simpa using ht) (half.trans he) le_rfl).2.1
  have hv' : vRate L t ≤ 0 := by
    have hv₀ : vRate L t / d + 6 ≤ 0 + 6 := (abs_le.mp hv).2.trans (by norm_num)
    simpa only [zero_mul] using (div_le_iff₀ hd).mp (le_of_add_le_add_right hv₀)
  exact finish_pair (n := n) (h := h) hL₁ hst ht hd hd₁ hW rfl hS hm hc hG hGt ht₀ hs₀
    hVt hVs hscale hmono hratio hdh hη hv' hz₁ hmark hsp hu hp B

end Z6
