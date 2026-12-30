module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.SmallSeedIntensityAndLikelihood
import Z6.Proofs.SmallSeedBiasedComparison
import Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Proofs.SmallSeedTiltedQueryBounds
import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Proofs.GhostHittingIntensityComparison
import Z6.Assembly.GhostHittingScoreDerivativeBound
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.NormalizedAttachmentPairRowTailAux
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.EntryAnalyticInitialPolynomialBoundsAndTimeMargins
import all Z6.Proofs.EntryInitialMarginsAndPaths
import all Z6.Proofs.EntryInitialThreeMarkCycles
import all Z6.Proofs.EntryAnalyticInitialPolynomialBoundsAndTimeMarginsAux2
import all Z6.Proofs.PhasedCycleHighDerivativeMomentBounds
import all Z6.Proofs.PhasedCycleHighDerivativeMomentBoundsAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.TwoSeededCycleSwitching
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Assembly.SwitchingLemma
import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.SpatialMomentFlow
import Z6.Assembly.MomentGenerator
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.TwoEndDeficitAndPathChordBounds
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.External.WeakLp
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Concentration.FirstEdge
public import Z6.Foundations.TreeGraph
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.TreeGraph
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux
import Z6.Proofs.OddFirstPathLargeNeighbourBoundaryAux
import Z6.Proofs.EntryEarlyAnalyticEstimatesAux
import all Z6.Proofs.TwoContactEndsPivotalBoundsAux3
/-! Uniform coarse history for the calibration at entry. -/
@[expose] public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary2419
abbrev Site := Fin 6 → ℤ
def InWindow (L : ℕ) (β : ℝ≥0) : Prop := (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Icc (entryS0 L / 32) (entryS0 L)
def Seeds (C₀ : ℝ) (Csmall : ℝ → ℝ) (L : ℕ) : Prop :=
  let S := InWindow L
  (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
    ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤ ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q)) ∧
  (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 ≤ q → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ → ∀ (U : Finset Site) (u : Site), u ∉ U → ∀ next : List (Bond × Bool) → Option Bond,
    let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m => (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
    let disc : List (Bond × Bool) → Set Site := fun T => insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}; let cap := ⌊R⌋₊ + 1; let queries := rangeCount L * cap
    (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧ (∀ x ∈ e.1, x ∉ U) ∧ ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) → (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) → (∀ ω, next (run ω queries) = none) →
    (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) → (disc (run ω queries)).ncard < cap → disc (run ω queries) = clusterOff U ω u) →
    let p := fun β : ℝ≥0 => 1 - Real.exp (-((β : ℝ) * entryJ L)); let ratio := fun T : List (Bond × Bool) => (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ((clusterOff U ω u).encard : ℝ≥0∞) * ENNReal.ofReal (ratio (run ω queries) ^ q) ∂percolationMeasure L βy) ≤ ENNReal.ofReal (Csmall q) * offMoment L βy U 1 u)
theorem seeds (C₀ : ℝ) : ∃ Csmall : ℝ → ℝ, ∀ L : ℕ, 1 ≤ L → (∀ β, InWindow L β → 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2) → Seeds C₀ Csmall L := by
  have hbox := ghost_hitting_free_box_limit_of_inputs @ghost_hitting_score_derivative_bound; have hghost := ghost_hitting_intensity_comparison_of_inputs @ghost_hitting_score_derivative_bound hbox; have hstop := small_seed_stopped_likelihood_bound_of_inputs small_seed_tilted_query_bounds hghost
  obtain ⟨hv, hq⟩ := small_seed_intensity_and_likelihood_of_inputs (small_seed_biased_comparison_of_inputs hstop) hstop C₀
  choose! V hV using hv
  choose! Q hQ using hq
  refine ⟨fun q => max (V q) (Q q), fun L hL hr => ⟨?_, ?_⟩⟩
  · intro y x hy hx h R q hR hq' hc f hf; refine (hV q hq' L hL y x R (hr y hy).1 h (hr x hx).2 hR hc hx.1 f hf).trans ?_; exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _
  · intro y x hy hx h R q hR hq' hc U u hu next run disc cap queries h1 h2 h3 h4
    refine (hQ q hq' L hL y x R (hr y hy).1 h (hr x hx).2 hR hc U u hu next h1 h2 h3 h4).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
private theorem loss_change {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) (m : ℕ) (hm : m = 1 ∨ m = 2) : (fun A D : Set Site => finLift (fun A' => finLift (fun D' =>
      (∑' x : Site, ENNReal.ofReal (attachWeight L A' x) * (offMoment L β A' m x - offMoment L β (A' ∪ D') m x)) / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) D) A) =
    (fun A D : Set Site => finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A) := by
  funext A D; apply congrArg (fun f => finLift f A); funext U; apply congrArg (fun f => finLift f D); funext V; rw [Auxiliary274.ell_eq hL hb m (by omega)]; by_cases h : U.card = 0
  · simp [Finset.card_eq_zero.mp h, contactLoss, contactLossNum, attachWeight]
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb); have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb)); rw [Auxiliary274.vm_eq hb m hm, ← ENNReal.ofReal_div_of_pos (by positivity), contactLoss, mul_assoc (flowG L β) (chiReal L β)]
open Auxiliary1014 (pairE)
private theorem pair_rescale {L : ℕ} {β : ℝ≥0} {C t x : ℝ} (ht : 1 ≤ t) {f g : Set Site → Set Site → ℝ≥0∞} (hf : pairE L β f ≤ ENNReal.ofReal (C * x)) (hg : ∀ A D, g A D ≤ ENNReal.ofReal t * f A D) : pairE L β g ≤ ENNReal.ofReal (t * C * x) := by
  rw [mul_assoc, ENNReal.ofReal_mul (zero_le_one.trans ht)]; refine (Auxiliary1014.pairE_mono L β hg).trans ?_; rw [Auxiliary1014.pairE_const_mul L β _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right hf _
private theorem test_rescale {L : ℕ} {β : ℝ≥0} {B : ℝ} (hG : 0 < flowG L β) (_hB : 0 ≤ B) (f : Finset Site → ℝ≥0∞) (hi : ∀ A : Set Site, ∀ x : Site, finLift f ((fun a => x + a) '' A) = finLift f A) (hc : ∀ A, A.Nonempty → f A ≤ ENNReal.ofReal (B / flowG L β)) (hv : volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal (entryJ L)) : ∃ g : Finset Site → ℝ≥0∞, (∀ A : Set Site, ∀ x : Site, finLift g ((fun a => x + a) '' A) = finLift g A) ∧ (∀ A, A.Nonempty → g A ≤ ENNReal.ofReal (1 / flowG L β)) ∧ volumeBiased L β (fun A => finLift g A ^ 2) ≤ ENNReal.ofReal (entryJ L) ∧ ∀ A, finLift f A = ENNReal.ofReal (max 1 B) * finLift g A := by
  let t := max 1 B; have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _); let g := fun A => ENNReal.ofReal t⁻¹ * f A; have he (A : Set Site) : finLift g A = ENNReal.ofReal t⁻¹ * finLift f A := by
    unfold finLift; split <;> simp [g]
  refine ⟨g, fun A x => by rw [he, hi, he], fun A ha => ?_, ?_, fun A => ?_⟩
  · refine (mul_le_mul_right (hc A ha) _).trans ?_; rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]; exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((inv_mul_le_iff₀ ht).mpr (by rw [mul_one]; exact le_max_right _ _)) hG.le)
  · refine le_trans ?_ hv; apply ENNReal.div_le_div_right; apply lintegral_mono; intro ω; apply mul_le_mul_right; apply pow_le_pow_left'; rw [he]; exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (le_max_left _ _)))
  · rw [he, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
private theorem pair_bounds {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) {C : ℝ} (_hC : 0 < C) :
    let j := entryJ L; let G := flowG L β; let χ := chiReal L β; let ζ := zetaReal L β; let P := pairE L β; let ell (m : ℕ) (A D : Finset Site) := ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ D) m x)
    let loss₀ (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' => ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A; let ca := ((1 / 250 : ℝ) / 8) / 4; let Cpair := fun B : ℝ => max 1 B * C; let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
    let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ; let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A; let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l; let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
    ((∀ f : Finset Site → ℝ≥0∞, (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (1 / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j → ∀ i l : ℕ, i + l ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
                (P (fun A C => mark i l A C * Y A C * (finLift f A + loss₀ m A C)) ≤ ENNReal.ofReal (C * j ^ (1 + ca))) ∧ (P (fun A C => mark i l A C * finLift f C * loss₀ m A C) ≤ ENNReal.ofReal (C * j ^ (1 + (1 / 200 : ℝ)))) ∧
                (P (fun A C => mark i l A C * ratio A C * loss₀ m A C ^ 2) ≤ ENNReal.ofReal (C * j ^ (1 + ca))) ∧ (P (fun A C => mark i l A C * loss₀ m C A * loss₀ m' A C) ≤ ENNReal.ofReal (C * j ^ (1 + ca))) ∧
                (P (fun A C => mark i l A C * ratio A C * loss₀ m A C * loss₀ m' A C) ≤ ENNReal.ofReal (C * j ^ (1 + ca)))) ∧
            (∀ i l : ℕ, i + l ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) → P (fun A C => mark i (l + s - 1) A C * Y A C * loss₀ p A C) ≤ ENNReal.ofReal (C * j ^ (1 + ca)) ∧ P (fun A C => mark i (l + p - 1) A C * Y A C * loss₀ s A C) ≤ ENNReal.ofReal (C * j ^ (1 + ca)))) → (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j → ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
                let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4; let cap := ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))
                P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧ P (fun A D => mark i l A D * finLift f D * loss m A D) ≤ ENNReal.ofReal (Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
                P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧ P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
                P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧ (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
                let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
                P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤ ENNReal.ofReal (Cpair 0 * j ^ (1 + ca))) := by
  intro j G χ ζ P ell loss₀ ca Cpair Y Z loss mark ratio h; have he (m : ℕ) (hm : m = 1 ∨ m = 2) : loss₀ m = loss m := loss_change hL hb hG m hm; constructor
  · intro B hB f hi hc hv i l hil m m' hm hm'; obtain ⟨g, gi, gc, gv, ge⟩ := test_rescale hG hB f hi hc hv; obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.1 g gi gc gv i l hil m hm m' hm'; rw [he m hm] at h₁ h₂ h₃ h₄ h₅; rw [he m' hm'] at h₄ h₅; have ht : 1 ≤ max 1 B := le_max_left _ _
    have hb' : 1 ≤ ENNReal.ofReal (max 1 B) := ENNReal.one_le_ofReal.mpr ht; refine ⟨pair_rescale ht h₁ ?_, pair_rescale ht h₂ ?_, pair_rescale ht h₃ ?_, pair_rescale ht h₄ ?_, pair_rescale ht h₅ ?_⟩
    · intro A D; rw [ge A, mul_left_comm (ENNReal.ofReal (max 1 B)), mul_add (ENNReal.ofReal (max 1 B))]; exact mul_le_mul_right (add_le_add le_rfl (le_mul_of_one_le_left' hb')) _
    · intro A D; rw [ge D]; exact le_of_eq (by ac_rfl)
    all_goals exact fun A D => le_mul_of_one_le_left' hb'
  · intro i l hil m p hm hp; have e := (h.2 i l hil m p hm hp).1; rw [he p hp] at e; simpa only [Cpair, max_eq_left zero_le_one, one_mul] using e
def Point (c₀ C₀ M : ℝ) (Cmom : ℕ → ℝ) (Cpair : ℝ → ℝ) (Cpiv : ℕ → ℝ) (J L : ℕ) (β : ℝ≥0) : Prop :=
  let j := entryJ L; let G := flowG L β; let χ := chiReal L β; let ξ := corrLength L β; let ζ := zetaReal L β; let lam := flowLambda L β; let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ; let Ω := j ^ (-(1 / 1000000 : ℝ)); let Ωplus := j ^ (-(1 / 128 : ℝ)); let ψ := F22.psiAtFrequency L β
  let square := ∑' (x : Site) (y : Site) (z : Site), twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z); let Δ := flowV L β ^ 2 * square.toReal / χ; let B := markedBlock L β (fun _ _ _ _ => 1)
  let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
      ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
  let H (A D : Set Site) : ℝ≥0∞ := (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
      if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) / (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
  let P (f : Set Site → Set Site → ℝ≥0∞) := rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
      ENNReal.ofReal (G * χ ^ 2)
  let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ); let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ; let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A; let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
  let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
  c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧ c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
  |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧ eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
  lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ J → volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧ twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
    volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤ ENNReal.ofReal (Cmom k)) ∧ square < ⊤ ∧ |Δ / lam - 1| ≤ C₀ * j ^ (1 / 4000000 : ℝ) ∧ (∀ θ, w θ ≤ 2 * Ω →
    let Φ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2)); let u := normalizedMark L β θ; let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A); let err := F22.operatorProfileError L β θ
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
      |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| + |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧ ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧ (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, w (k i) ≤ 2 * Ω) →
    let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
    Integrable (fun q => f q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
  (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧ (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
    F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧ (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧ volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤ ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
  boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧ P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧ (∀ k : ℕ, 2 ≤ k → k ≤ J → P (fun A D => Y A D ^ k) ≤ ENNReal.ofReal (Cmom k * j ^ (1 + 1 / 500 : ℝ))) ∧ (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
    (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
    volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j → ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4; let cap := ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))
    P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧ P (fun A D => mark i l A D * finLift f D * loss m A D) ≤ ENNReal.ofReal (Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
    P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧ P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
    P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧ (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤ ENNReal.ofReal (Cpair 0 * j ^ (1 + ca))) ∧ (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site), (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
      ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
      (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧ (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
    let E (ω : Bond → Bool) (v : Site) :=
      let σ := closeAt U ω
      ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧ ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
          ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard : ℝ≥0∞) ≤ ENNReal.ofReal R
    (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp
        (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧ (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)
private theorem threshold (T : ℕ → ℕ) (J : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ k ≤ J, T k ≤ L := by
  filter_upwards [eventually_ge_atTop ((Finset.range (J+1)).sup T)] with L hL k hk
  exact (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hL
private theorem common (a b c d e f : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ a ≤ C ∧ b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C ∧ f ≤ C := by
  exact ⟨max 1 (max a (max b (max c (max d (max e f))))), by simp [le_max_iff]⟩
private theorem enlarge {x y z : ℝ} (h : x ≤ y) (hz : 0 ≤ z) : ENNReal.ofReal (x * z) ≤ ENNReal.ofReal (y * z) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hz)
theorem history (h_entry_correlation_length_dominates_interaction_range : by
      exact ∃ Cb > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → ∀ z : Fin 6 → ℤ, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (h_entry_early_alternating_operator : by
      exact
        ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧ (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ; let _d := fun θ => 1 - (Jhat θ).re; let G := flowG L β; let B := markedBlock L β (fun _ _ _ _ => 1); let raw (θ : UnitAddTorus (Fin 6)) := F22.clusterOperatorNorm L β θ (fun f => B f - (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f);
        0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧ boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧ ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧ ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 → let j := entryJ L; let Ω := j ^ (-(1 / 128 : ℝ)); let ξ := corrLength L β; let B := markedBlock L β (fun _ _ _ _ => 1); let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => ‖(∑' z : Fin 6 → ℤ, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) / ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2));
        Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧ boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧ (∀ θ, let R := max 1 (torusFreqNorm θ * ξ); R ≤ 4 * Ω → let ψ := F22.psiAtFrequency L β θ; Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧ |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧ (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
        F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧ (∀ θ, Ω < torusFreqNorm θ * ξ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧ (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧ (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧ (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs)
    (h_entry_early_analytic_estimates : by
      exact
        ∃ Cabs > (0 : ℝ), ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ), 0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook → 0 ≤ C₀ → 1 ≤ h → 1 ≤ r → ∃ Cb C radius a cut A : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧ EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧ let Site := Fin 6 → ℤ; let G := flowG L β; let χ := chiReal L β; let ζ := zetaReal L β; let j₀ := entryJ L; let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) / ENNReal.ofReal (G * χ ^ 2); let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ;
        let ell (m : ℕ) (A D : Finset Site) := ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ D) m x); let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' => ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A; (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 → ∀ f : Set Site → ℝ≥0∞, (∀ (x : Site) A, f ((· + x) '' A) = f A) → (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ → E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ); let D (m : ℕ) := finLift (attachRate L β m); let Dstar := fun A => 1 + D 1 A + D 2 A; let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) * mergeRate L A D * f D ∂percolationMeasure L β) / ENNReal.ofReal (G * χ * A.card); let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞); let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l; let κ : ℝ := (1 / 250 : ℝ) / 8; let ca := κ / 4;
        E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧ (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧ (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) + E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧ (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧ (∀ f : Finset Site → ℝ≥0∞, (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ → ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
        (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧ (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
        (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) → E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧ E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (flowTime L β = entryS0 L / 32 → let bound := entryJ L ^ (-A); (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax → (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧ |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧ ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card → cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
        |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧ (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n, |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| + |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
    (h_entry_large_contact_hilbert_schmidt_from_coarse_history : by
      exact
        ∀ (Cb Cenv Ctail : ℝ) (Kvol : ℕ → ℝ) (ς : ℝ) (hς : 0 < ς) (hς₁ : ς ≤ 1 / 100), ∃ m : ℕ, 1 ≤ m ∧ ∃ Chs > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyG Cb L → (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L; let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β; volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) ≤ ENNReal.ofReal (Kvol m) ∧ (∀ θ, w θ ≤ j ^ (-(1 / 8) : ℝ) → (markedKernelHat L β θ).re ≤ Cenv * (1 + w θ) ^ (-4 + ς)) ∧ (∫⁻ θ in {θ | j ^ (-(1 / 8) : ℝ) < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β) ≤ ENNReal.ofReal (Ctail * j ^ (14 / 100 : ℝ))) → EntryLargeContact Chs L)
    (h_entry_early_finite_marked_profiles : by
      exact
        ∃ Cb > (0 : ℝ), ∀ Klook ≥ (0 : ℝ), ∃ K ≥ max 1 Klook, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L; let Ω := j ^ (-(1 / 1000000 : ℝ)); let ψ := F22.psiAtFrequency L β; Cb * entryR L ≤ flowTime L β - K * Real.log (1 / j) ∧ (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * Ω → let Φ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2)); let u := normalizedMark L β θ; let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A);
        let err := F22.operatorProfileError L β θ; 0 < phi L β θ ∧ Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧ (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1) (rootedLaw L β)) ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| + |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| + |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧ ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧ (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) → let F (A : Set (Fin 6 → ℤ)) := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A; Integrable (fun q => F q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧ let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ), twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z); let Δ := flowV L β ^ 2 * square.toReal / chiReal L β;
        square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ))
    (h_entry_early_pivotal_and_small_seed_estimates : by
      exact
        ∀ (C₀ Klook : ℝ) (hKlook : 0 ≤ Klook), (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R → let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1); (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧ (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1); let z := volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1)); (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j) ∂percolationMeasure L β) ≤ ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧ (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1); let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v => let σ := closeAt U ω; ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧ ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧ ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard : ℝ≥0∞) ≤ ENNReal.ofReal R;
        (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) ∧ ( (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ), (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L → flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ → ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A =>
        if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤ ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q₀)) ∧ ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ), (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L → flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U → ∀ next : List (Bond × Bool) → Option Bond, let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m => (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] [];
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T => insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}; let cap := ⌊R⌋₊ + 1; let N := rangeCount L * cap; (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧ (∀ x ∈ e.1, x ∉ U) ∧ ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) → (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) → (∀ ω, next (run ω N) = none) → (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) → (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) → let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L));
        let ratio := fun T : List (Bond × Bool) => (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod; (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ((clusterOff U ω u).encard : ℝ≥0∞) * ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤ ENNReal.ofReal C * offMoment L βy U 1 u))
    (h_entry_coarse_inputs_for_early_analytic_estimates : by
      exact
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧ ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A → ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧ EntrySigmaFourthMoment Cσ L ∧ (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → let H := Real.log (1 / entryJ L); ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L → |flowTime L β - flowTime L γ| ≤ Klook * H → let r := chiReal L γ / chiReal L β;
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧ c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧ |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧ |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L; let H := Real.log (1 / j); let G := flowG L β; let χ := chiReal L β; let ξ := corrLength L β; let ζ := zetaReal L β; let lam := flowLambda L β;
        Cb * entryR L ≤ flowTime L β - Klook * H ∧ c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧ eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧ lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧ (∀ k : ℕ, 1 ≤ k → k ≤ order → volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧ Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧ twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧ volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤ ENNReal.ofReal (Cmom k)) ∧ j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧ ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ → let r := chiReal L γ / χ; let scale := (1 - r) / (G * r * χ); 0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧ |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_early_triple_weighted_and_positive_pair_contacts : by
      exact
        ∃ Cabs > (0 : ℝ), ∀ (order : ℕ) (C₀ : ℝ), 0 ≤ C₀ → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let v := eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ); v ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2 * entryR L ^ 2) ∧ (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2)) ∧ let Site := Fin 6 → ℤ; let G := flowG L β; let χ := chiReal L β; let ζ := zetaReal L β; let j₀ := entryJ L; let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A => ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) / ENNReal.ofReal (G * χ ^ 2);
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ; let ell (m : ℕ) (A D : Finset Site) := ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ D) m x); let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' => ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A; let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ); let D (m : ℕ) := finLift (attachRate L β m); let Dstar := fun A => 1 + D 1 A + D 2 A;
        let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) * mergeRate L A D * f D ∂percolationMeasure L β) / ENNReal.ofReal (G * χ * A.card); let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞); let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l; let κ : ℝ := (1 / 250 : ℝ) / 8; let ca := κ / 4; E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧ (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
        (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) + E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧ (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧ (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) → volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ → ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) → (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
        (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧ (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) → E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧ E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)))) :
    ∃ c₀ C₀ M : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ Cmom : ℕ → ℝ, ∃ Cpair Csmall : ℝ → ℝ, ∃ Cpiv : ℕ → ℝ, ∀ J : ℕ, ∀ᶠ L : ℕ in atTop, (∀ β, InWindow L β → Point c₀ C₀ M Cmom Cpair Cpiv J L β) ∧ Seeds C₀ Csmall L := by
  obtain ⟨B,hB,Lx,_,xirange⟩ := h_entry_correlation_length_dominates_interaction_range; obtain ⟨Bo,O,_,_,_,op⟩ := h_entry_early_alternating_operator; obtain ⟨D,_,Lo,_,hop⟩ := op 0 le_rfl; obtain ⟨_,_,ana⟩ := h_entry_early_analytic_estimates
  obtain ⟨_,E,_,_,_,_,_,_,_,_,_,_,La,_,rows⟩ := ana 1 (1/100) 1 1 1 1 0 1 1 1 1 1 1 one_pos (by norm_num) one_pos one_pos one_pos one_pos le_rfl zero_le_one le_rfl le_rfl; obtain ⟨_,_,prof⟩ := h_entry_early_finite_marked_profiles; obtain ⟨_,_,P,_,Lp,_,hp⟩ := prof 0 le_rfl
  obtain ⟨short,piv,long,_⟩ := h_entry_early_pivotal_and_small_seed_estimates 0 0 le_rfl
  choose! Cpiv cp using piv
  obtain ⟨Bc,c,M,_,hc,_,coarse⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  choose R U V _ _ Lm _ hm using fun k => coarse 0 1 k le_rfl one_pos
  obtain ⟨T,_,triple⟩ := h_entry_early_triple_weighted_and_positive_pair_contacts
  choose W hW Lw _ hw using fun k => triple k 1 zero_le_one
  obtain ⟨m,_,F,_,Lf,hs⟩ := h_entry_large_contact_hilbert_schmidt_from_coarse_history Bc E E (fun m => R (m+1) (m+1)) (1/100) (by norm_num) le_rfl; obtain ⟨C,hC,hU,hD,hP,hO',hF,hT⟩ := common (max M (U 0)) D P O F T; obtain ⟨hmC,hUC⟩ := max_le_iff.mp hU; obtain ⟨S,hS⟩ := seeds C
  refine ⟨c,C,M,hc,zero_lt_one.trans_le hC,fun k => max (R k k) (W k), fun B => max 1 B * W 0,S,Cpiv,?_⟩; intro J; filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lx, eventually_ge_atTop Lo, eventually_ge_atTop La, eventually_ge_atTop Lp, eventually_ge_atTop Lf,
    eventually_ge_atTop (Lm (m+1)), threshold Lm J, threshold Lw J, Auxiliary1055.margins hB (K := 0) le_rfl zero_lt_one] with L hL lx lo la lp lf lm rm rw' gap
  have hbase := hm 0 L (rm 0 (Nat.zero_le J)); have hj := entryJ_pos hL; have hj' : entryJ L ≤ 1 := by
    apply inv_le_one_of_one_le₀; exact_mod_cast rangeCount_pos hL
  have large : EntryLargeContact F L := by
    apply hs L lf hbase.1; intro β hb hl hu; obtain ⟨_,_,tail,_,_,_,env,_⟩ := (rows L la).2.1 β hb hl hu; refine ⟨?_, fun θ ht => ?_, tail⟩
    · rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb]; obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mom,_⟩ := (hm (m+1) L lm).2.2.2.2.2 β hb hl hu; exact ENNReal.ofReal_le_ofReal (mom (m+1) (Nat.succ_pos _) le_rfl).2.1
    · apply ((env θ).2.2.2 _).1; rw [one_mul]; exact ht.trans (Real.rpow_le_rpow_of_exponent_ge hj hj' (by norm_num))
  have basic := hbase.2.2.2.2.2; constructor
  · intro β hβ; obtain ⟨hb,hl,hu⟩ := hβ; obtain ⟨hlo,hg,hv,hbM,hξ,_,_,hhalf,hupper,_,_,_,_,_,hdr,heta,hlp,hlq,_,_,_,hclock,_⟩ := basic β hb hl hu; have hlo' : Bc * entryR L ≤ flowTime L β := by simpa only [zero_mul,sub_zero] using hlo
    obtain ⟨_,_,_,_,hlam,hlam',_⟩ := hbase.2.2.2.2.1 β hb hlo' hu β hb hlo' hu (by simp); obtain ⟨hg0,hg1,_,hv1⟩ := flowG_flowV_bounds hL hb; obtain ⟨_,freq,marks,hsq,_,hd⟩ := hp L lp β hb hl hu; obtain ⟨_,bd,_,op1,op2,op3,hsB,_⟩ := (hop L lo).2.1 β hb hl hu
    obtain ⟨_,_,hy,_,_,_,_,_,hpair⟩ := hw 0 L (rw' 0 (Nat.zero_le J)) β hb hl hu; have pairs := pair_bounds hL hb hg0 (hW 0) hpair; refine ⟨hlam,hlam'.trans (mul_le_mul_of_nonneg_right hUC hj.le),hg,hg1.trans hC, hv,hv1.trans hC,hbM,hdr.trans (mul_le_mul_of_nonneg_right hmC hj.le),
      heta.trans (enlarge hmC hj.le),hlp,hlq.trans (mul_le_mul_of_nonneg_right hmC hj.le), hhalf,hupper.trans (by norm_num),xirange L lx β hb (le_trans ?_ hl) hu,
      hclock.trans (min_le_right _ _),?_,hsq,hd.trans (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hj.le _)),?_,?_,?_,hsB.trans ?_, (large β hb hl hu).trans (enlarge hF (Real.rpow_nonneg hj.le _)),bd.trans ?_,
      hy.trans (enlarge hT (Real.rpow_nonneg hj.le _)),?_,pairs.1,pairs.2, fun q hq _ => cp q hq L hL β hb hl hu, long L hL β hb hl hu,short L hL β hb hl hu⟩
    · linarith only [gap.1, show 0 ≤ entryS0 L from sq_nonneg _]
    · intro k hk hkJ; obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mom,_⟩ := (hm k L (rm k hkJ)).2.2.2.2.2 β hb hl hu; obtain ⟨a,b,_,_,d,e⟩ := mom k hk le_rfl; exact ⟨a,b.trans (le_max_left _ _),d.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hξ.le _)),e.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    · intro θ ht; obtain ⟨_,s,f,e,_,a,b,d⟩ := freq θ ht; exact ⟨s,f,e,a.trans (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hj.le _)), b.trans (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hj.le _)), d.trans (enlarge hP (Real.rpow_nonneg hj.le _))⟩
    · intro k hk ht; have a := marks k hk ht; exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hj.le _))⟩
    · exact fun θ => ⟨fun ht => (op1 θ ht).trans (enlarge hD (Real.rpow_nonneg hj.le _)), fun ht => (op2 θ ht).trans (enlarge hD (Real.rpow_nonneg hj.le _)),op3 θ⟩
    · apply ENNReal.ofReal_le_ofReal; apply hO'.trans; apply le_mul_of_one_le_right (zero_le_one.trans hC); rw [zpow_neg, one_le_inv₀ (by positivity)]; norm_cast; exact pow_le_one₀ hg0.le hg1
    · apply ENNReal.ofReal_le_ofReal; refine (mul_le_mul_of_nonneg_right hO' (sq_nonneg _)).trans ?_; apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC); rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hj hj' (by norm_num)
    · intro k hk hkJ; exact ((hw k L (rw' k hkJ) β hb hl hu).2.2.2.1 k hk le_rfl).trans (enlarge (le_max_right _ _) (Real.rpow_nonneg hj.le _))
  · apply hS L hL; rintro β ⟨hb,hl,hu⟩; obtain ⟨_,_,_,_,_,_,_,hl',hu',_⟩ := basic β hb hl hu; exact ⟨hl',hu'.trans (by norm_num)⟩
/-- For a fixed logarithmic wait, the entry interval lies inside the time
bound with exponent one and the wait ends by the eighth of the entry time. -/
theorem entryCalibrationWindow {j₀ K : ℝ} (hj₀ : 0 < j₀) : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ 0 < entryJ L ∧ entryJ L < j₀ ∧ 1 + entryS0 L ≤ (entryJ L)⁻¹ ∧ entryS0 L / 16 + K * Real.log (1 / entryJ L) ≤ entryS0 L / 8 := by
  have hD : Tendsto (fun L : ℕ => (rangeCount L : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp; exact tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans (two_mul_le_rangeCount L)) tendsto_id
  have hj : Tendsto entryJ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD; filter_upwards [eventually_ge_atTop 1, hj.eventually (gt_mem_nhds hj₀), tendsto_log_rangeCount.eventually_ge_atTop 1, ((Real.tendsto_exp_div_pow_atTop 2).comp tendsto_log_rangeCount).eventually_ge_atTop 5,
    tendsto_entryS0_div_log.eventually_ge_atTop (16 * K)] with L hL hjL hlog hExp hWait
  have hd : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  change 5 ≤ Real.exp (Real.log (rangeCount L)) / Real.log (rangeCount L) ^ 2 at hExp; rw [Real.exp_log hd, le_div_iff₀ (by positivity : 0 < Real.log (rangeCount L) ^ 2)] at hExp
  have hlog₁ : 1 ≤ (Real.log (rangeCount L)) ^ 2 := by nlinarith
  have hlog₂ : Real.log (rangeCount L) ≤ (Real.log (rangeCount L)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ Real.log (rangeCount L) by linarith)]
  refine ⟨hL, entryJ_pos hL, hjL, ?_, ?_⟩
  · rw [entryJ, inv_inv, entryS0_eq]; nlinarith
  · rw [one_div, entryJ, inv_inv]; have hlogpos : 0 < Real.log (rangeCount L) := by linarith
    have hw := (le_div_iff₀ hlogpos).mp hWait; linarith
/-- The exponent 16 works across all fixed finite families. Only the range threshold depends on the
family. -/
theorem initial (h_entry_coarse_early_regime : by
      exact ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ (∀ L : ℕ, L₀ ≤ L → EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              let J := fun z => ENNReal.ofReal (interaction L z); let τ := twoPoint L β; let τ2 := τ ⋆ᵣ₊ τ; let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ; let d := fun θ => 1 - (Jhat θ).re
              0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
              c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧ |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
              eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧ eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧ (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
              (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧ (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧ (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
          (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧ twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (N : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ β, InWindow L β →
      let bound := entryJ L ^ (-(16 : ℝ))
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ N + 3 → (∀ i : Fin q, cycleSum L β q (markVector [0,i]) < ⊤ ∧ |normalizedCycleSum L β q (markVector [0,i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧ ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card → cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧ (∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
        |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
        |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound) ∧ ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 := by
  obtain ⟨B,C,c,hB,hC,hc,L₀,hL₀,coarse,near,_⟩ := h_entry_coarse_early_regime; obtain ⟨M,hM,close⟩ := near (1/2) (by norm_num); let k := N+3; have hD : Tendsto (fun L : ℕ => (rangeCount L : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_; exact tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans (two_mul_le_rangeCount L)) tendsto_id
  filter_upwards [eventually_ge_atTop M, Auxiliary1055.margins hB (K := 0) le_rfl zero_lt_one, hD.eventually_ge_atTop 10,hD.eventually_ge_atTop (Real.exp 2),hD.eventually_ge_atTop (2*C),
    hD.eventually_ge_atTop (7 * Auxiliary1055.factor k * 2^k / c), hD.eventually_ge_atTop (2 * 6^k * C / c), hD.eventually_ge_atTop ((3 + 60 * 36 ^ (k+1)) * 2^(k+1) / c), entryCalibrationWindow (K := 0) zero_lt_one] with L hLM gap hd he hdC hf h3 h4 hwin
  rintro β ⟨hb,hl,hu⟩ bound; have hL := hL₀.trans (hM.trans hLM); have low : B * entryR L ≤ flowTime L β := by
    linarith only [gap.1, hl, show 0 ≤ entryS0 L from sq_nonneg _]
  obtain ⟨hg,hv,hs⟩ := Auxiliary896.lowerBoundsOfApproximation (close L hLM β hb low hu); obtain ⟨_,_,weak,data⟩ := coarse L (hM.trans hLM); obtain ⟨_,_,_,_,_,_,_,hlam,_,_,_,_,_,hr⟩ := data β hb low hu; let D := (rangeCount L : ℝ); have hj := entryJ_pos hL; have hd' : D = (entryJ L)⁻¹ := by simp [entryJ,D]
  have ht : flowTime L β ≤ D := by rw [hd']; linarith only [hu,hwin.2.2.2.1]
  have hpos : 0 < D := lt_of_lt_of_le (by norm_num) hd; have htwo (q : ℕ) [NeZero q] (hq : 2 ≤ q) (hqk : q ≤ k) (i : Fin q) := Auxiliary1055.normalized hc hL hb hg hlam hpos hs (Auxiliary1055.height hL hb hd' hd he hdC ht
      (Auxiliary1055.radius_bound hL hb hs).1 (weak β hb low hu) hC hq) i hq hqk
  have heq : bound = D ^ 16 := by
    dsimp only [bound]; rw [hd',Real.rpow_neg hj.le,inv_pow]; norm_num
  have hd1 : 1 ≤ D := le_trans (by norm_num) hd; refine ⟨fun q _ hq hqk => ⟨fun i => ?_,fun m hm => ?_⟩,?_, (htwo 2 le_rfl (by unfold k; omega) 1).2.1,(Auxiliary896.phasedPathCurvature hL hb 0).1⟩
  · obtain ⟨hfin,_,hbnd⟩ := htwo q hq hqk i; exact ⟨hfin,hbnd.trans (Auxiliary1055.absorb hL hc hd' hf)⟩
  · obtain ⟨hfin,hbnd⟩ := Auxiliary898.result hL hb hc hC hg hv hlam hr hq hqk m hm; rw [heq]; exact ⟨hfin,hbnd.trans (h3.trans (le_self_pow₀ hd1 (by decide)))⟩
  · intro n _ hn i; rw [heq]; refine (Auxiliary896.paths hc hL hb hg hlam hs (k := k) (by unfold k; omega) i).2.trans ?_; calc
      _ = (3 + 60 * 36 ^ (k+1)) * 2^(k+1) / c * D := by rw [hd']; field_simp
      _ ≤ D * D := mul_le_mul_of_nonneg_right h4 hpos.le
      _ ≤ D ^ 16 := by rw [← sq]; exact pow_le_pow_right₀ hd1 (by decide)
open Auxiliary367 Auxiliary1317

-- The fourth pair moment and the two marginal moments are taken on the entry interval.
private theorem entryReady (R m : ℕ) (hR : 1 ≤ R) (x X M : ℝ) (hx : 0 < x) (F : ℕ → ℝ) (B : ℝ → ℝ) (P : ℕ → ℝ) : ∃ C > (0:ℝ), ∀ L : ℕ, 1 ≤ L → entryJ L ≤ 1 → X*entryJ L ≤ 1 → ∀ b, InWindow L b → Point x X M F B P (4*R+2*m+4) L b → Ready L b m R C ∧ M2 L b (testRow L b m R) ≤ ENNReal.ofReal (C / flowG L b) := by
  let V := 1+|F (R*4+2)|; have hV : 0 < V := by unfold V; positivity
  let Cs := F (2*m+1); let A := 1+|Cs|; let D := pivC R M (P (R*4)) V; let d := ENNReal.ofReal |F 4|; let H := ((1+d*3)*2).toReal; have hH : 0 ≤ H := ENNReal.toReal_nonneg; have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ D := by unfold D pivC; positivity
  have ha : A ≤ totalC m R A D H := le_add_of_nonneg_right (by unfold fac; positivity); refine ⟨_,hA.trans_le ha,?_⟩; intro L hL1 hj1 hX b hw pt; have hb := hw.1; obtain ⟨hl,hl',hg',_,_,_,hBM,_,_,_,_,hb',_,hj,_,mom,_,_,_,_,_,_,_,_,_,ym,_,_,piv,_⟩ := pt; have hg := hx.trans_le hg'
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb); have hd := (mul_pos hx (entryJ_pos hL1)).trans_le hl; have hd1 := hl'.trans hX; have hbx : 0 < (b : ℝ) := (by norm_num : (0:ℝ)<1/2).trans_le hb'
  have hb0 := NNReal.coe_pos.mp hbx; have hξ := Auxiliary92.corrLength_pos hL1 hbx hb; have hsp := (mom (2*m+1) (by omega) (by omega)).2.2.1; have hp : pivRaw L b (R*4) (P (R*4)) := piv _ (by omega) (by omega); have hr : pair L b (fun U V' => 2 * (1 + 3 * Y L (s L b) U V' ^ 4)) ≤ ENNReal.ofReal H := by
    unfold H; rw [ENNReal.ofReal_toReal (by unfold d; finiteness)]; simp_rw [mul_comm (2:ℝ≥0∞), mul_comm (3:ℝ≥0∞)]; rw [pair_mul _ (by finiteness),pair_add hb,pair_mul _ (by finiteness),pair_eq,pair_eq]; refine mul_le_mul_left (add_le_add (Auxiliary2963.pair_one_le hL1 hb) (mul_le_mul_left ((ym 4 (by decide) (by omega)).trans ?_) _)) _
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_abs_self _) (by have := entryJ_pos hL1; positivity)).trans (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one (entryJ_pos hL1).le hj1 (by norm_num))))
  have hmean := (moment_generator hL1 hb).2.1; have hn := Auxiliary103.sigma_nonneg hL1 hb hg hmean; have hg1 := Auxiliary103.flowG_le_one hL1 hb hg hmean; let p := 2*(2*m+1); have h₁ : 0 ≤ twoPointMoment L b p := tsum_nonneg fun z => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg _ _ _)
  have h₂ : 0 ≤ sigmaMoment L b p := tsum_nonneg fun z => mul_nonneg (by positivity) (hn _); have h₃ := hsp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)); have htau : ∑' z, ENNReal.ofReal (normalizedTwoPoint L b z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L b) (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb, ENNReal.ofReal_one]
  obtain ⟨hμ,hσ,_⟩ := spatial_moment_flow hL1 hb0 hb p; have hu := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega) (normalizedTwoPoint_nonneg L b) htau hμ ((le_add_of_nonneg_right h₂).trans h₃)
  have hu' := W_bound hξ (abs_nonneg Cs) (m := m*4) (by unfold p; omega) (normalizedTwoPoint_nonneg L b) htau hμ ((le_add_of_nonneg_right h₂).trans h₃); have hv := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega)
    hn (Auxiliary103.sigma_mass hL1 hb hg hmean) hσ ((le_add_of_nonneg_left h₁).trans h₃)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := b) (by simpa using hb)); have hz := Auxiliary1005.zbound hb hζ rfl (R*4); rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb] at hz
  have hz' := hz.trans_le (ENNReal.ofReal_le_ofReal (show _ ≤ V from (mom (R*4+2) (by omega) (by omega)).2.1.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))); have hf := Auxiliary529.switchingFactor_pos L b hL1 hbx; have hn' : 0 < clockScale L b := by unfold clockScale; positivity
  have hcost : Auxiliary367.E L b (fun ω _ _ x v => Auxiliary1317.D (corrLength L b) (clockScale L b) m R ω x v ^ 4) ≤ ENNReal.ofReal ((A+D)/flowG L b) := single_le hL1 hb hg (by positivity) fun U x _ => cost_off hb hA.le hB hu' U x (piv_est hV hb hb' hg hf hn' hBM hp hz' U x)
  refine ⟨⟨hL1,hb,hb0,hg,hg1,hχ,hξ,hd,hd1,hj,hA.trans_le ha,hu.trans (ENNReal.ofReal_le_ofReal ha), hv.trans (ENNReal.ofReal_le_ofReal ha), hn, fun {_} _ hr' i k hk =>
    combined hA hB hH hb hg hg1 hn' hξ hj hr hcost hr' i k hk⟩,?_⟩
  have hs0 : s L b ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hχ)).ne'; have hc := (collapse hb hg (F := testRow L b m R) (c := 4) (by finiteness) (row_le hs0 m R)).trans (add_le_add hr (mul_le_mul_left hcost _)); refine hc.trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hH (by positivity)]; apply ENNReal.ofReal_le_ofReal; rw [le_div_iff₀ hg,add_mul,mul_right_comm _ (4:ℝ),div_mul_cancel₀ _ hg.ne']
  have hfac : 1 ≤ fac m R := by unfold fac; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))
  unfold totalC; exact (add_le_add (mul_le_of_le_one_right hH hg1) le_rfl).trans (le_add_of_nonneg_of_le hA.le (by rw [← mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith only [hfac])))

theorem entryJets (R m : ℕ) (hR : 1 ≤ R) (x X M : ℝ) (hx : 0 < x) (F : ℕ → ℝ) (B : ℝ → ℝ) (P : ℕ → ℝ) : ∃ C > (0:ℝ), ∀ L : ℕ, 1 ≤ L → entryJ L ≤ 1 → X*entryJ L ≤ 1 → ∀ β, InWindow L β → Point x X M F B P (4*R+2*m+4) L β → ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * corrLength L β ≤ 1 →
      let G := flowG L β; let χ := chiReal L β; let phase (b : ℝ) := phasedCycleSum L b.toNNReal r i
      let err (k : EuclideanSpace ℝ (Fin 6)) :=
        let ρ := markRayleigh L β (fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        deriv (fun b => phase b k) (β : ℝ) - (2 * G * χ : ℝ) * ρ * phase β k - (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.succ k - (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.castSucc k
      DifferentiableAt ℝ (fun b => phase b w) (β : ℝ) ∧ ∀ d : ℕ, d ≤ m → ∀ e : Fin 6,
        let shift (z : ℝ) := w + z • EuclideanSpace.single e (1:ℝ)
        ‖iteratedDeriv d (fun z => err (shift z)) 0‖ / (G*χ) + ‖iteratedDeriv d (fun z => phase β (shift z)) 0‖ ≤ C * corrLength L β ^ d * cycleUnitU L β r * entryJ L ^ (-(2 : ℤ)) := by
  obtain ⟨C,hC,h⟩ := entryReady R m hR x X M hx F B P; have hf := factorC_pos m R hC; let K := factorC m R C * C / x^2; have hK : 0 < K := by unfold K; positivity
  refine ⟨K / x^2,by positivity,?_⟩
  intro L hL hj1 hX β win pt r inst hr hrr i hi w hw G χ ph err; have a := (h L hL hj1 hX β win pt).1; have hb := win.1; have hb₀ := NNReal.coe_pos.mpr a.hb0; have sw : Sw L β m r := by
    intro t _ k hk; have hs : Auxiliary1017.Switch L β := fun R hR G hG => ((switching_lemma hL a.hb0 hb).1 R hR G hG).2; have ho : Auxiliary1017.Paths := fun _ _ _ hc => (pivotal_path_order hc).1
    have hsw := Auxiliary1017.formula hL a.hb0 hb hr hs ho (g := fun _ A B v y _ _ => charge L β m A B v y) (fun _ _ _ _ _ _ => measurable_const) k 0 t (Fin.zero_le _) hk; have hn := div_pos (mul_pos a.hg a.hχ) (Auxiliary529.switchingFactor_pos L β hL hb₀); unfold switchingFactor at hn
    simp only [Auxiliary1017.scale, ENNReal.ofReal_inv_of_pos (pow_pos hn (r-2))] at hsw; exact hsw
  have hid : IdRay L β := fun θ => by
    obtain ⟨_,h₁,h₂⟩ := sigma_transform_eq_rayleigh hb θ; exact h₁.trans h₂
  obtain ⟨he,hh,hd⟩ := Auxiliary1317.estimate a hrr sw hid i hi w hw; refine ⟨((hd w).hasDerivAt (Ici_mem_nhds hb₀)).differentiableAt,?_⟩; have eq : err = remF L β i := by
    funext z; dsimp only [err,ph,G,χ]; rw [((hd z).hasDerivAt (Ici_mem_nhds hb₀)).deriv]; simp only [Dβ,remF,Q,H,Complex.real_smul,Real.toNNReal_coe]; unfold Auxiliary543.freq; ring
  have eq' : ph β = H L β i := by simp [ph,H]
  rw [eq,eq']; intro d hd' e shift; have hg := (mul_le_of_le_one_right hx.le (Real.rpow_le_one a.hd.le a.hd1 (by norm_num : (0:ℝ) ≤ 0.287))).trans pt.2.2.1
  have hi' := Auxiliary1317.finish a r hx hg; have hx' := a.hξ; have hp : 0 < cycleUnitU L β r := (a.units r).1; have hj := entryJ_pos hL; refine (add_le_add (div_le_div_of_nonneg_right (he.bd e d hd') (mul_pos a.hg a.hχ).le) (hh.bd e d hd')).trans ?_
  have hbase : errB L β m R r C / (G*χ) + budget L β r C ≤ K * cycleUnitU L β r * flowLambda L β ^ (-2:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hx' m); convert hi' using 1
    · unfold G χ; ring
    · unfold K; ring
  have hl : flowLambda L β ^ (-2:ℝ) ≤ (x*entryJ L) ^ (-2:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) pt.1 (by norm_num); have q := mul_le_mul_of_nonneg_right (hbase.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (pow_pos hx' d).le; rw [Real.rpow_neg (by positivity), Real.rpow_two,mul_pow] at q
  rw [zpow_neg,zpow_ofNat]; convert q using 1 <;> ring
private theorem polyCap {r R : ℕ} (hr : r ≤ R) (ξ n : ℝ) (ω : Conf) (y : Fin 2 → Auxiliary367.Site) (w : Auxiliary367.Site) {u t : ℝ≥0∞} (hu : 1 ≤ u) (ht : 1 ≤ u^64000*t) : poly r n ω (y 0) (y 1) w ≤ ENNReal.ofReal (3^R) * (u + Auxiliary1317.F ξ n 0 (64001*R) ω y w * t) := by
  refine (poly_le hr ξ n 0 ω y w).trans (mul_le_mul_right ?_ _); have h (i : Fin 2) (hi : Auxiliary1317.D ξ n 0 (64001*R) ω (y i) w ^2 ≤ Auxiliary1317.F ξ n 0 (64001*R) ω y w) : Auxiliary1317.D ξ n 0 R ω (y i) w ≤ u + Auxiliary1317.F ξ n 0 (64001*R) ω y w * t := by
    let a := max 1 (Auxiliary367.dist n ω (y i) w); have ha : 1 ≤ a := le_max_left _ _; refine max_le ?_ (by simp only [Auxiliary1317.W,pow_zero,ENNReal.ofReal_one]; exact hu.trans le_self_add); rcases le_total (a^R) u with h|h
    · exact h.trans le_self_add
    have hh : a^R * (a^R)^64000 ≤ Auxiliary1317.F ξ n 0 (64001*R) ω y w := by
      rw [← pow_succ',← pow_mul,mul_comm R]; exact (le_self_pow₀ (one_le_pow₀ ha) (by decide : (2:ℕ) ≠ 0)).trans ((pow_le_pow_left₀ zero_le (le_max_left _ _) 2).trans hi)
    exact le_add_of_nonneg_of_le zero_le ((le_mul_of_one_le_right (show 0 ≤ a^R from zero_le) (ht.trans (mul_le_mul_left (pow_le_pow_left₀ zero_le h _) _))).trans (by rw [← mul_assoc]; exact mul_le_mul_left hh _))
  exact max_le (h 0 le_self_add) (h 1 le_add_self)
variable {L r R : ℕ} {β : ℝ≥0}
private theorem flat (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) (f : Shape → Shape → ℝ≥0∞) : M2 L β (fun _ A B _ _ => f A B) ≤ pair L β (fun A B => f A B * Y L (s L β) A B) := by
  have hs : s L β ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg (chiReal_pos (by simpa using hb)))).ne'; refine (collapse hb hg (H := fun _ _ _ _ _ => 0) (u := fun A B => f A B * Y L (s L β) A B) (c := 0) (by simp) ?_).trans (by rw [mul_zero,add_zero]); intro ω A B
  rw [two_one L A B (fun _ _ => f A B) 0, mul_zero,add_zero,one_scale L A B (fun _ _ => f A B),mul_assoc]; exact le_of_eq (congrArg (oneRow L A B (fun _ _ => f A B) * ·) (ENNReal.div_mul_cancel hs ENNReal.ofReal_ne_top).symm)

private noncomputable def tailSum (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ≥0∞) [NeZero r] (i k : Fin r) := rootBracket L β (fun ω A => ∑' H : {H : Shape // H ∈ clusters ω ∧ H ≠ A},
      ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val), (∏ j, J L (x j) (y j)) * ((ENNReal.ofReal (clockScale L β ^ (r - 2)))⁻¹ * ((branch ω (x 1) (x 0) v).choose (0 : Fin r).val : ℝ≥0∞) *
            ((branch ω (x 0) (x 1) v).choose (k.val - (0 : Fin r).val) : ℝ≥0∞) * ((branch ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) * ((branch ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
            f A H)) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
private theorem tailSum_le [NeZero r] (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) (hn : 0 < clockScale L β) (hr : r ≤ R) (i k : Fin r) (hk : k < i) (f : Shape → Shape → ℝ≥0∞) {d u t : ℝ≥0∞} (hd : d ≠ ⊤) (hu' : u ≠ ⊤) (ht' : t ≠ ⊤) (hu : 1 ≤ u) (ht : 1 ≤ u^64000*t) (hf : ∀ A B, f A B ≤ (1 + Y L (s L β) A B) * d) : tailSum L β f i k ≤ pair L β (fun A B => f A B * Y L (s L β) A B) * (2 * ENNReal.ofReal (3^R) * u) + 2 * M2 L β (testRow L β 0 (64001*R)) * (ENNReal.ofReal (3^R) * t * d) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_left (flat hb hg f) _) le_rfl); unfold M2 tailSum; rw [← mul_div_assoc, ← ENNReal.mul_div_right_comm, ← ENNReal.mul_div_right_comm, ← ENNReal.add_div]; apply ENNReal.div_le_div_right; change _ ≤ _ + 2 * rows L β (valRow L β 0 (64001*R)) * _
  rw [← both_rows hb 0 (64001*R), ← rows_mul _ (by finiteness), ← rows_mul _ (by finiteness), ← rows_add hb]; unfold rows rootBracket; refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _; let A := cluster ω 0
  have flip' : valRow L β 0 (64001*R) ω B A = ∑' (v : A) (_w : B.val) (x : Fin 2 → A) (y : Fin 2 → B.val), (∏ j, J L (x j) (y j)) * testRow L β 0 (64001*R) ω B A (fun j => x j) v := by
    unfold valRow twoRow; rw [tsum_comm]; refine tsum_congr fun v => tsum_congr fun w => ?_; rw [tsum_comm]; refine tsum_congr fun x => tsum_congr fun y => congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_); unfold J; rw [← Bridge.interaction_neg L, neg_sub]
  unfold A at flip'; dsimp only
  rw [flip']; unfold valRow twoRow; simp only [← tsum_add, ← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun v => tsum_le_tsum fun w => tsum_le_tsum fun x => tsum_le_tsum fun y => ?_; dsimp only
  rw [← mul_add, mul_assoc (∏ j, J L (x j) (y j)), mul_assoc (∏ j, J L (x j) (y j)), ← mul_add]; apply mul_le_mul_right; unfold testRow; simp only [Y, Auxiliary45.mergeRate_symm L B.val (cluster ω 0)]
  have h := (branches ω (fun j => x j) (fun j => y j) v w _ hn i k hk).trans (add_le_add (polyCap hr (corrLength L β) _ ω (fun j => y j) w hu ht) (polyCap hr (corrLength L β) _ ω (fun j => x j) v hu ht)); refine (mul_le_mul_left h _).trans ?_; let D := ENNReal.ofReal ((3:ℝ)^R)
  let F' := Auxiliary1317.F (corrLength L β) (clockScale L β) 0 (64001*R) ω; let T := F' (fun j => y j) w + F' (fun j => x j) v; calc
    _ = f A B * (2 * D * u) + D * T * t * f A B := by unfold D T F' A; ring
    _ ≤ f A B * (2 * D * u) + D * T * t * ((1 + Y L (s L β) A B)*d) := add_le_add le_rfl (mul_le_mul_right (hf A B) _)
    _ = _ := by unfold D T F' A Y; ring
private theorem scalarTail {j x d C G l : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hx : 0 < x) (hd : 0 < d) (hC : 0 < C) (hg : x ≤ G) (hl : x*j ≤ l) (R : ℕ) : d * j^(1+1/8000:ℝ) * (2*3^R*j^(-(1/32000):ℝ)) + 2*(C/G)*(3^R*j^2*d) ≤ ((d*2*3^R+2*(C/x)*3^R*d)/x * j^(1/32000:ℝ))*l := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)); have ho := Real.rpow_le_rpow_of_exponent_ge hj hj1 (show (1/32000:ℝ)+1 ≤ 1+1/8000+ -(1/32000) by norm_num)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hj hj1 (show (1/32000:ℝ)+1 ≤ 2 by norm_num)
  rw [Real.rpow_add hj,Real.rpow_add hj (1/32000:ℝ) 1,Real.rpow_one] at ho; rw [Real.rpow_two,Real.rpow_add hj,Real.rpow_one] at h₂; have hv := div_le_div_of_nonneg_left hC.le hx hg; calc
    _ = d*2*3^R*(j^(1+1/8000:ℝ)*j^(-(1/32000):ℝ)) + 2*(C/G)*3^R*d*j^2 := by ring
    _ ≤ d*2*3^R*(j^(1/32000:ℝ)*j) + 2*(C/x)*3^R*d*(j^(1/32000:ℝ)*j) := by have := hx.trans_le hg; gcongr
    _ = _ := by field_simp
private theorem switchSmall (R : ℕ) (hR : 1 ≤ R) (x X M d : ℝ) (hx : 0 < x) (hd : 0 < d) (F : ℕ → ℝ) (B : ℝ → ℝ) (P : ℕ → ℝ) : ∃ C > (0:ℝ), ∀ L : ℕ, 1 ≤ L → entryJ L ≤ 1 → X*entryJ L ≤ 1 → ∀ β, InWindow L β → Point x X M F B P (4*(64001*R)+2*0+4) L β → ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i k : Fin r, k < i → ∀ f : Shape → Shape → ℝ≥0∞, (∀ A B, f A B ≤ (1 + Y L (s L β) A B) * ENNReal.ofReal d) → pair L β (fun A B => f A B * Y L (s L β) A B) ≤ ENNReal.ofReal (d*entryJ L^(1+1/8000:ℝ)) → (∫⁻ ω, Auxiliary1017.original L (fun _ A B _ _ _ _ => f A B) ω k 0 i ∂percolationMeasure L β) ≤ ENNReal.ofReal (cycleUnitU L β r * (C*entryJ L^(1/32000:ℝ))) := by
  obtain ⟨C,hC,h⟩ := entryReady (64001*R) 0 (by omega) x X M hx F B P; refine ⟨(d*2*3^R+2*(C/x)*3^R*d)/x,by positivity,?_⟩
  intro L hL hj1 hX β win pt r inst hr hrr i k hk f hf hp; obtain ⟨a,hm⟩ := h L hL hj1 hX β win pt; have hb := win.1; have hs : Auxiliary1017.Switch L β := fun R hR G hG => ((switching_lemma hL a.hb0 hb).1 R hR G hG).2; have ho : Auxiliary1017.Paths := fun _ _ _ hc => (pivotal_path_order hc).1
  have hsw := Auxiliary1017.formula hL a.hb0 hb hr hs ho (g := fun _ A B _ _ _ _ => f A B) (fun _ _ _ _ _ _ => measurable_const) k 0 i (Fin.zero_le _) hk; have hn : 0 < clockScale L β := div_pos (mul_pos a.hg a.hχ) (Auxiliary529.switchingFactor_pos L β hL (NNReal.coe_pos.mpr a.hb0)); have hn' := hn; unfold clockScale switchingFactor at hn'
  simp only [Auxiliary1017.scale, ENNReal.ofReal_inv_of_pos (pow_pos hn' (r-2))] at hsw; have hU := (a.units r).1; have hj := entryJ_pos hL; have hg := a.hg; rw [ENNReal.ofReal_mul hU.le,mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hU).ne' ENNReal.ofReal_ne_top,hsw,
    mul_comm,← div_eq_mul_inv,ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr a.hd).ne' ENNReal.ofReal_ne_top]
  have hu : 1 ≤ ENNReal.ofReal (entryJ L ^ (-(1/32000):ℝ)) := ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by norm_num)); have ht : 1 ≤ ENNReal.ofReal (entryJ L^(-(1/32000):ℝ))^64000 * ENNReal.ofReal (entryJ L^2) := by
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← Real.rpow_mul_natCast hj.le, ← Real.rpow_two, ← Real.rpow_add hj,show (-(1/32000):ℝ)*(↑(64000:ℕ))+2 = 0 by norm_num,Real.rpow_zero,ENNReal.ofReal_one]
  refine (tailSum_le hb hg hn hrr i k hk f ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hu ht hf).trans ((add_le_add (mul_le_mul_left hp _) (mul_le_mul_left (mul_le_mul_right hm _) _)).trans ?_); have hl := a.hd; rw [← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (scalarTail hj hj1 hx hd hC pt.2.2.1 pt.1 R)
end Z6.Auxiliary2419
