module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Defs.EntryStanding
import Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux2
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux4
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux8
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTail
import all Z6.Proofs.CollapsedPathDomainChangeTailBounds
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux3
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5

/-! # Phased path remainder spatial bounds on a history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

theorem phased_path_remainder_spatial_bounds_on_history_v2 (n : ℕ) [NeZero n]
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∀ j : ℕ, 1 ≤ j →
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b jₕ : ℝ), a ≤ b → 0 < jₕ → jₕ < j₀ →
      1 + b ≤ jₕ ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
        let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := jₕ ^ (-(1 / 1000000 : ℝ))
        let Ωplus := jₕ ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * jₕ ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        c₀ * jₕ ≤ lam ∧ lam ≤ C₀ * jₕ ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * jₕ ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * jₕ) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * jₕ ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * jₕ ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal jₕ →
          ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let cap := ENNReal.ofReal (Cpair C_f * jₕ ^ (1 + ca))
          P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧
          P (fun A D => mark i l A D * finLift f D * loss m A D) ≤
            ENNReal.ofReal (Cpair C_f * jₕ ^ (1 + 1 / 200 : ℝ)) ∧
          P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧
          P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
          P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap) ∧
        (∀ i l : ℕ, i + l ≤ 2 → ∀ m p : ℕ, (m = 1 ∨ m = 2) → (p = 1 ∨ p = 2) →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => mark i (l + m - 1) A D * Y A D * loss p A D) ≤
            ENNReal.ofReal (Cpair 0 * jₕ ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ jₕ ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * jₕ ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * jₕ ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * jₕ ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * jₕ ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * jₕ ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * jₕ ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * jₕ ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * jₕ ^ (3 / 5 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / jₕ) ≤ flowTime L β →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)
        ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
          (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
          ContDiffAt ℝ 2 (E w) 0 ∧
          ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ C * jₕ ^ c ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
              C * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * j) * jₕ ^ (-(2 : ℤ)) := by
  open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory Auxiliary2977.PathErrorMajorantsAfterTruncationChoice in
  classical
  have hca : 0 < ca / 2 := by norm_num [ca]
  obtain ⟨q, hq, hExp⟩ := aux36_order_choice hca
  refine ⟨ca / 2 * (1 - 1 / (q : ℝ)) - 2 / (q : ℝ), hExp, ?_⟩
  intro M j hj
  obtain ⟨s, hs⟩ := exists_nat_gt ((K₀ + 2) / alpha n)
  have hsα : K₀ + 2 ≤ (s : ℝ) * alpha n := (div_lt_iff₀ (alpha_pos n)).mp hs |>.le
  have hs₀ : 1 ≤ s := by
    by_contra! h
    have hz : s = 0 := by omega
    simp [hz] at hsα
    linarith
  obtain ⟨Jw, hJw, Dw, hDw, hW⟩ := aux36_polynomial (M := M) hC₀ hc₀ Cmom Cpiv
    2 0 (s + (n - 1) + 1) (s + (n - 1) + 2) (by omega)
  obtain ⟨Jd, _, Dd, hDd, hD⟩ := aux36_polynomial (M := M) hC₀ hc₀ Cmom Cpiv
    1 0 (s + (n - 1) + 1) (s + (n - 1)) (by omega)
  obtain ⟨Jc, _, Cc, hCc, hC⟩ := Chord.aux36_chord_control n c₀ C₀ M hc₀ hC₀ Cmom Cpiv
  obtain ⟨Jh, _, Dh, hDh, hHigh⟩ := aux36_high_on_history n j hj c₀ C₀ M hc₀ hC₀ Cmom Cpiv
  obtain ⟨Jq, _, Dq, hDq, hHighQ⟩ := aux36_high_on_history n q (by omega) c₀ C₀ M hc₀ hC₀ Cmom Cpiv
  let J := max Jw (max Jd (max Jc (max Jh Jq)))
  let Rw := (2 + C₀) * max (Cpair 3) 0
  let Rd := max (Cpair 0) 0
  let t := -((n - 1 : ℕ) : ℝ) * alpha n
  let P := 2 * (Rw + Rd) * c₀ ^ t +
    (8 * Dw * C₀ ^ (((s + 2 : ℕ) : ℝ) * alpha n) + 4 * Dd * C₀ ^ ((s : ℝ) * alpha n)) / c₀
  let A := P / c₀ + Cc
  have hRw : 0 ≤ Rw := mul_nonneg (by positivity) (le_max_right _ _)
  have hRd : 0 ≤ Rd := le_max_right _ _
  have hA : 0 < A := by
    have hP : 0 ≤ P := by unfold P; positivity
    unfold A
    positivity
  obtain ⟨Cc', hCc', hCurve⟩ := aux36_curvature_power hq hca hA hDq
  let C := Cc' + Dh
  have hCpos : 0 < C := add_pos hCc' hDh
  refine ⟨J, hJw.trans (le_max_left _ _), 1, one_pos, C, hCpos,
    1 / 2, by norm_num, ?_⟩
  intro L hL a b jₕ hab hjₕ hjₕ₀ hwindow Site S hHist hSmall βa hβa ha β hβ hLate
    Site Shape Tuple Test LabelWeight one G χ ξ U path phased r D H X Y Ch DD E line w hw hwm hwr
  have hb := hβ.1
  have hdata := hHist β hβ
  obtain ⟨hlam, huLam, hcG, hCG, hV, hV', hB, hDrift, hVar, hPfin, hLoss, hbhalf, hbTwo,
    hInt, hMom, hY2, hForce, hForce', hPiv, hExpPiv, -⟩ := hdata
  have hjₕ₁ : jₕ ≤ 1 := by linarith
  have hb₀ : 0 < β := NNReal.coe_pos.mp (by linarith)
  have hG := hc₀.trans_le hcG
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hlamPos := (mul_pos hc₀ hjₕ).trans_le hlam
  have hR : 1 + flowTime L β ≤ jₕ ^ (-K₀) :=
    (add_le_add_right hβ.2.2 1).trans hwindow
  have hYY : Auxiliary1304.pair L β (fun A B =>
      (mergeRate L A B / ENNReal.ofReal (G * χ)) ^ 2) ≤ ENNReal.ofReal C₀ :=
    hY2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₀.le
      (Real.rpow_le_one (by positivity) hjₕ₁ (by norm_num))))
  have hvol (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ J) :
      volumeMoment L β k < ⊤ ∧
      (volumeMoment L β k).toReal / (χ * zetaReal L β ^ (k - 1)) ≤ Cmom k ∧
      volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
        ENNReal.ofReal (Cmom k) :=
    ⟨(hMom k hk hk').1, (hMom k hk hk').2.1, (hMom k hk hk').2.2.2⟩
  have hr : Auxiliary541.raw L β s (n - 1) / ENNReal.ofReal (G ^ 2 * χ ^ 3) ≤
      ENNReal.ofReal (Dw * jₕ ^ (-K₀)) :=
    (hW L β hL hb hbhalf hcG hB _ hR
      (fun k hk hk' => hvol k hk (hk'.trans (le_max_left _ _)))
      (fun k hk hk' => hPiv k hk (hk'.trans (le_max_left _ _))) hExpPiv hYY).2
  have hd : Auxiliary1300.raw L β s (n - 1) / ENNReal.ofReal (G * χ ^ 2) ≤
      ENNReal.ofReal (Dd * jₕ ^ (-K₀)) :=
    (hD L β hL hb hbhalf hcG hB _ hR
      (fun k hk hk' => hvol k hk (hk'.trans ((le_max_left Jd _).trans (le_max_right _ _))))
      (fun k hk hk' => hPiv k hk (hk'.trans ((le_max_left Jd _).trans (le_max_right _ _))))
      hExpPiv hYY).1
  have hCJ : Jc ≤ J := (le_max_left Jc _).trans ((le_max_right Jd _).trans (le_max_right _ _))
  have hch := hC L β jₕ hL hb hjₕ hjₕ₁ hlam hcG hB hbhalf hLoss
    ⟨fun k hk hk' => (hMom k hk (hk'.trans hCJ)).2.1,
      fun k hk hk' => hPiv k hk (hk'.trans hCJ)⟩ hY2
  have hFD : Auxiliary1304.pair L β (fun A B => (mergeRate L A B / ENNReal.ofReal (G * χ)) *
      Auxiliary1304.loss L β 1 A B) ≤ ENNReal.ofReal (Rd * jₕ ^ (1 + ca)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    simpa only [Auxiliary1304.pair, Auxiliary1304.loss, ca, Nat.zero_add, Nat.sub_self, pow_zero, one_mul] using
      hForce' 0 0 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl)
  have hSmallE (k : Space) (hk : ‖k‖ * ξ ≤ 1) :
      ‖E w k‖ / (G * χ * cycleUnitU L β (n + 1)) ≤ A * jₕ ^ (ca / 2) := by
    have hVar' : markVariance L β (Auxiliary541.angle k) ≤ ENNReal.ofReal (C₀ * jₕ) :=
      (le_iSup (fun θ => markVariance L β θ) _).trans (le_add_left le_rfl |>.trans hVar)
    have hFW := aux36_wave_pair hL hb hG hC₀ hjₕ hjₕ₁ k hk hVar' (C := Cpair 3)
      (by
        intro f hf hsize hv
        have h := hForce 3 (by norm_num) f hf (fun F _ => hsize F) hv 0 0 (by decide)
          1 1 (Or.inl rfl) (Or.inl rfl)
        exact ⟨by simpa only [Auxiliary1304.pair, Auxiliary1304.loss, pow_zero, one_mul] using h.2.1,
          by simpa only [Auxiliary1304.pair, Auxiliary1304.loss, pow_zero, one_mul] using h.2.2.2.1⟩)
    have hnorm := aux36_small_remainder s hL hb₀ hb hcG hc₀ hC₀ hjₕ hjₕ₁ hlam huLam
      hsα hRw hRd hDw hDd hCc.le k hk hFW hFD hr hd hch w hw hwm
    have hU : 0 < G * χ * cycleUnitU L β (n + 1) := by
      rw [show G * χ * cycleUnitU L β (n + 1) =
        flowLambda L β * (G ^ (n + 2) * χ ^ (n + 3)) from unit_eq n L β]
      positivity
    have hnorm' : ‖E w k‖ₑ ≤ ENNReal.ofReal ((A * (G * χ * cycleUnitU L β (n + 1))) *
        jₕ ^ (ca / 2)) := hnorm
    apply (div_le_iff₀ hU).mpr
    calc
      ‖E w k‖ ≤ (A * (G * χ * cycleUnitU L β (n + 1))) * jₕ ^ (ca / 2) := by
        rw [← toReal_eNorm]
        have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm'
        rw [ENNReal.toReal_ofReal (by positivity)] at hn
        exact hn
      _ = _ := by ring
  let U₀ := G * χ * cycleUnitU L β (n + 1)
  have hU₀ : 0 < U₀ := by
    unfold U₀
    rw [show G * χ * cycleUnitU L β (n + 1) =
      flowLambda L β * (G ^ (n + 2) * χ ^ (n + 3)) from unit_eq n L β]
    positivity
  have hJtail : max Jh Jq ≤ J := (le_max_right Jc _).trans ((le_max_right Jd _).trans (le_max_right _ _))
  have hP' (J' : ℕ) (hJ' : J' ≤ J) : Chord.MomentBounds L β J' Cmom Cpiv :=
    ⟨fun k hk hk' => (hMom k hk (hk'.trans hJ')).2.1, fun k hk hk' => hPiv k hk (hk'.trans hJ')⟩
  have hSp (J' : ℕ) (hJ' : J' ≤ J) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ J') :=
    (hMom k hk (hk'.trans hJ')).2.2.1
  have hYY' : Auxiliary367.pairs L β (fun A F => (mergeRate L A F / ENNReal.ofReal (G * χ)) ^ 2) ≤
      ENNReal.ofReal C₀ := hYY
  have hHigh' := hHigh L β jₕ hL hb hbhalf hcG hB hjₕ hjₕ₁ hlam hInt
    (hP' Jh ((le_max_left Jh Jq).trans hJtail)) (hSp Jh ((le_max_left Jh Jq).trans hJtail))
    hYY' w hw hwm
  have hHighQ' := hHighQ L β jₕ hL hb hbhalf hcG hB hjₕ hjₕ₁ hlam hInt
    (hP' Jq ((le_max_right Jh Jq).trans hJtail)) (hSp Jq ((le_max_right Jh Jq).trans hJtail))
    hYY' w hw hwm
  have hJQ (k : Space) (hk : ‖k‖ * ξ ≤ 1) : Jet (2 * q) ξ k (E w) (Dq * U₀ * jₕ ^ (-(2 : ℤ))) :=
    hHighQ' k hk
  have hLeft := hCurve (E w) ξ U₀ jₕ (Real.sqrt_nonneg _) hU₀ hjₕ hjₕ₁ hSmallE
    (fun k hk => ⟨(hJQ k hk).hd, fun e =>
      ((hJQ k hk).bd e (2 * q) le_rfl).trans_eq (by ring)⟩)
  refine ⟨hLeft.1, hLeft.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hDh.le) (by positivity)), ?_⟩
  intro k hk
  have hJ : Jet (2 * j) ξ k (E w) (Dh * U₀ * jₕ ^ (-(2 : ℤ))) := hHigh' k hk
  refine ⟨hJ.hd, fun e => (hJ.bd e (2 * j) le_rfl).trans ?_⟩
  have hCC : Dh ≤ C := le_add_of_nonneg_left hCc'.le
  calc
    _ ≤ (C * U₀ * jₕ ^ (-(2 : ℤ))) * ξ ^ (2 * j) := by
      have hx : 0 ≤ ξ := Real.sqrt_nonneg _
      gcongr
    _ = _ := by unfold U₀; ring

end Z6
