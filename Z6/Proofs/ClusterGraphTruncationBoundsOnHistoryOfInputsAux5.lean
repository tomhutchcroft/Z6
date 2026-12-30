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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.DeficitPositivity
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClusterGraphTruncationBoundsAux
import Z6.Proofs.ClusterGraphTruncationBoundsAux2
import all Z6.Evolution.StoppedPositiveLossBounds
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux2
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux3
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux4

/-!
# Cluster graph truncation on the history window: assembly

Powers of `λ` are converted to powers of `j` by `λ ≤ C₀ j`. The pair masses come from the loss
bound of the package and from its pair clause.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2701

open Z6.Auxiliary2975.ClusterGraphTruncationBounds (raw_finite pairMass)

/-- Conversion of a power of `λ` to a power of `j`. -/
theorem lam_pow_le {lam j C₀ P e : ℝ} (hl : 0 < lam) (hj : 0 < j) (hC₀ : 0 < C₀)
    (hlj : lam ≤ C₀ * j) (he : 0 ≤ e) (he2 : e ≤ P + 2) :
    lam ^ e ≤ (C₀ + 1) ^ (P + 2) * j ^ e := by
  calc lam ^ e ≤ (C₀ * j) ^ e := Real.rpow_le_rpow hl.le hlj he
    _ = C₀ ^ e * j ^ e := Real.mul_rpow hC₀.le hj.le
    _ ≤ (C₀ + 1) ^ (P + 2) * j ^ e := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hj.le _)
        exact (Real.rpow_le_rpow hC₀.le (by linarith) he).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) he2)

/-- The arithmetic of the window: `λ` is small, `λ` to the cutoff exponent is `j ^ γ`, and the
cutoff exponent lies in `[γ/2, 2γ]`. -/
theorem window_arith {lam j c₀ C₀ γ : ℝ} (hj : 0 < j) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (h1 : c₀ * j ≤ lam) (h2 : lam ≤ C₀ * j) (hjm : j ≤ 1 / (C₀ + 1) ^ 2) (hjc : j ≤ c₀) :
    0 < lam ∧ lam < 1 ∧ lam ^ (γ * Real.log j / Real.log lam) = j ^ γ ∧
      (0 < γ → γ / 2 ≤ γ * Real.log j / Real.log lam ∧ γ * Real.log j / Real.log lam ≤ 2 * γ) := by
  have hl : 0 < lam := lt_of_lt_of_le (mul_pos hc₀ hj) h1
  have hjm' : (C₀ + 1) ^ 2 * j ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hjm; linarith
  have hlam1 : lam < 1 := by
    have : C₀ * j < (C₀ + 1) ^ 2 * j := by nlinarith
    linarith
  have hj1 : j < 1 := by nlinarith
  have hlogj : Real.log j < 0 := Real.log_neg hj hj1
  have hlogl : Real.log lam < 0 := Real.log_neg hl hlam1
  refine ⟨hl, hlam1, ?_, fun hγ => ?_⟩
  · rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
    congr 1
    have := hlogl.ne
    field_simp
  have hsq1 : lam ^ 2 ≤ j := by
    have : lam ^ 2 ≤ (C₀ * j) ^ 2 := pow_le_pow_left₀ hl.le h2 2
    nlinarith
  have hsq2 : j ^ 2 ≤ lam := by nlinarith
  have hl2 := Real.log_le_log (by positivity) hsq2
  have hl1 := Real.log_le_log (by positivity) hsq1
  rw [Real.log_pow] at hl1 hl2
  push_cast at hl1 hl2
  rw [mul_div_assoc]
  constructor
  · have hr : (1 / 2 : ℝ) ≤ Real.log j / Real.log lam := by
      rw [le_div_iff_of_neg hlogl]; linarith
    nlinarith
  · have hr : Real.log j / Real.log lam ≤ 2 := by
      rw [div_le_iff_of_neg hlogl]; linarith
    nlinarith

set_option linter.unusedVariables false in

theorem target
    (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ jp, u jp ≠ w jp)
    (connected : ∀ i jp, Relation.ReflTransGen
      (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp)
    (deg : Fin v → ℕ) (hd : 2 ≤ ∑ i, deg i) (hd' : (∑ i, deg i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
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
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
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
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let cut := γ * Real.log j / Real.log lam
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, j ^ (-γ) < Z (A i)) ∨
          (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ jp, ENNReal.ofReal (Gχ * j ^ (-γ)) < mergeRate L (A (u jp)) (A (w jp))
        let event := fun odd => withCutoff L β (graph odd) deg cut
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun jp => u jp = i ∨ w jp = i).card
        let onCycle := fun jp => Relation.ReflTransGen
          (fun deg b => ∃ k, k ≠ jp ∧ ((u k = deg ∧ w k = b) ∨ (u k = b ∧ w k = deg))) (u jp) (w jp)
        let full := exposureG L β (graph (fun _ => false)) root deg
          (withCutoff L β (graph (fun _ => false)) deg cut fun _ _ _ _ => 1)
        let rawG := exposureSum L β (graph (fun _ => false)) root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) deg (fun _ _ _ _ => 1)
        let rawJo := fun odd => exposureSum L β (graph odd) root
          (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
            ∀ i ∈ (graph odd).parityClass false,
              (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
          (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) deg
          (fun _ _ _ _ => 1)
        rawG < ⊤ ∧
        exposureG L β (graph (fun _ => false)) root deg (event (fun _ => false)) ≤ C * j ^ P ∧
        (∀ odd, (∀ jp, odd (u jp) ≠ odd (w jp)) → (∀ i, degree i ≤ 2) →
          rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root deg (event odd) ≤ C * j ^ P) ∧
        ((∃ jp, onCycle jp) → full ≤ C * j ^ (1 - 30 * s * γ)) ∧
        ((∀ jp, onCycle jp) → v + 1 ≤ s → full ≤ C * j ^ (1 + 1 / 2000 - 30 * s * γ)) := by
  intro M
  set M' := max M 2 with hM'def
  have hM2 : 2 ≤ M' := le_max_right _ _
  obtain ⟨Ng, hNg⟩ := hist_genuine hs (u := u) (w := w) loopless connected deg hd hγ hP hM2 hc₀
  obtain ⟨No, hNo⟩ := hist_odd_tail hs u w root loopless connected deg hd hd' hγ hP hM2 hc₀
  let R := 1 + C₀ / c₀ + C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ)
  have hR1 : 1 ≤ R := by
    have : 0 ≤ C₀ / c₀ := by positivity
    have : 0 ≤ C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ) := by positivity
    change 1 ≤ 1 + C₀ / c₀ + C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ)
    linarith
  obtain ⟨Nf, hNf⟩ := hist_full hs u w root loopless connected deg hd hd' hγ hM2 hc₀ hR1
  let J := Ng + No + Nf + 1
  let B := 1 + ∑ k ∈ Finset.range (J + 1), |Cmom k|
  have hB : 0 < B := by positivity
  have hCm (k : ℕ) (hk : k ≤ J) : Cmom k ≤ B := by
    have h1 : |Cmom k| ≤ ∑ k ∈ Finset.range (J + 1), |Cmom k| :=
      Finset.single_le_sum (f := fun k => |Cmom k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have := le_abs_self (Cmom k)
    linarith
  obtain ⟨Cg, hCg, hg⟩ := hNg hB
  obtain ⟨Co, hCo, ho⟩ := hNo hB
  obtain ⟨Cf, hCf, hf⟩ := hNf hB
  let E := (C₀ + 1) ^ (P + 2)
  have hE : 0 < E := by positivity
  have h8 : 0 < 8 * M' := by linarith
  let j₀ := min (Real.exp (-1)) (min (1 / (C₀ + 1) ^ 2) (min c₀ ((8 * M') ^ (-(1 / γ)))))
  have hj₀ : 0 < j₀ := by
    refine lt_min (Real.exp_pos _) (lt_min (by positivity) (lt_min hc₀ (by positivity)))
  have hj₀1 : j₀ < 1 :=
    (min_le_left _ _).trans_lt (by simp)
  refine ⟨J, by omega, 1, one_pos, (Cg + Co + Cf) * E, by positivity, j₀, ⟨hj₀, hj₀1⟩, ?_⟩
  intro L hL a b j hab hj hjj₀ _ Site S hH _ βa hSa hfa β hSβ htime
  obtain ⟨h1, h2, h3, -, -, -, h7, -, -, h10, h11, h12, h13, -, -, h16, -, -, -, -, -, -, h23,
    -⟩ := hH β hSβ
  intro graph lam Gχ cut Z bad event degree onCycle full rawG rawJo
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := hSβ.1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβc
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hjm : j ≤ 1 / (C₀ + 1) ^ 2 :=
    hjj₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hjc : j ≤ c₀ :=
    hjj₀.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjM : j ≤ (8 * M') ^ (-(1 / γ)) :=
    hjj₀.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hje : j ≤ Real.exp (-1) := hjj₀.le.trans (min_le_left _ _)
  obtain ⟨hl, hlam1, hcut, hcutb⟩ := window_arith (γ := γ) hj hc₀ hC₀ h1 h2 hjm hjc
  obtain ⟨hcut1, hcut2⟩ := hcutb hγ
  change lam ^ cut = j ^ γ at hcut
  change γ / 2 ≤ cut at hcut1
  change cut ≤ 2 * γ at hcut2
  have hneg1 : lam ^ (-cut) = j ^ (-γ) := by
    rw [Real.rpow_neg hl.le, hcut, ← Real.rpow_neg hj.le]
  have hmul (c : ℝ) : lam ^ (c * cut) = j ^ (c * γ) := by
    rw [mul_comm c cut, Real.rpow_mul hl.le, hcut, ← Real.rpow_mul hj.le, mul_comm γ c]
  have hneg3 : lam ^ (-3 * cut) = j ^ (-3 * γ) := hmul (-3)
  -- the remaining local hypotheses
  have hft : 1 ≤ flowTime L β := by
    have ha0 : 0 ≤ a := hfa ▸ flowTime_nonneg (by simpa using hSa.1)
    have hlog : 1 ≤ Real.log (1 / j) := by
      rw [Real.le_log_iff_exp_le (by positivity), one_div, le_inv_comm₀ (Real.exp_pos _) hj,
        ← Real.exp_neg]
      exact hje
    have := htime
    linarith only [this, ha0, hlog]
  have hx : 8 * M' ≤ lam ^ (-cut) := by
    rw [hneg1]
    calc 8 * M' = ((8 * M') ^ (-(1 / γ))) ^ (-γ) := by
          rw [← Real.rpow_mul h8.le, show -(1 / γ) * -γ = 1 by field_simp, Real.rpow_one]
      _ ≤ j ^ (-γ) := Real.rpow_le_rpow_of_nonpos hj hjM (by linarith only [hγ])
  have hglo : c₀ * lam ≤ flowG L β := (mul_le_of_le_one_right hc₀.le hlam1.le).trans h3
  have hBf : flowB L β ≤ M' := h7.trans (le_max_left _ _)
  have hmom (N : ℕ) (hN : N ≤ J) : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B :=
    fun k hk hk' => (h16 k hk (hk'.trans hN)).2.1.trans (hCm k (hk'.trans hN))
  -- the pair masses
  have hG := Auxiliary243.flowG_pos hL hβc
  have hden : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by positivity
  have hQ := (deficit_positivity hL hβc).2.2.2.2.2.2.2.2
  have hp1 : pairMass L β 1 ≤ ENNReal.ofReal (R * lam) := by
    have hcontact : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
    have hE1 : pairMass L β 1 = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
      unfold pairMass
      simp only [pow_one]
      rw [pair_loss_bracket_div L β _ hcontact]
      have hproduct : ENNReal.ofReal (flowG L β * chiReal L β) *
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
        rw [← ENNReal.ofReal_mul (mul_pos hG hχ).le]
        congr 1
        ring
      rw [← hproduct]
      simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcontact) (Or.inl ENNReal.ofReal_ne_top),
        mul_assoc]
    rw [hE1, ← ENNReal.ofReal_toReal h10.ne, ← ENNReal.ofReal_div_of_pos hden]
    refine ENNReal.ofReal_le_ofReal ?_
    have hl1 : (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j := by
      refine le_trans ?_ h11
      exact div_le_div_of_nonneg_right (by linarith only [hQ]) hden.le
    have hjl : C₀ * j ≤ C₀ / c₀ * lam := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith only [mul_le_mul_of_nonneg_left h1 hC₀.le]
    have : C₀ / c₀ * lam ≤ R * lam := by
      refine mul_le_mul_of_nonneg_right ?_ hl.le
      have : 0 ≤ C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ) := by positivity
      change C₀ / c₀ ≤ 1 + C₀ / c₀ + C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ)
      linarith only [this]
    linarith only [hl1, hjl, this]
  have hp2 : pairMass L β 2 ≤ ENNReal.ofReal (R * lam ^ (1 + 1 / 2000 : ℝ)) := by
    refine (show pairMass L β 2 ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) from h23).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hjl : j ≤ lam * c₀⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hc₀]; linarith only [h1]
    calc C₀ * j ^ (1 + 1 / 250 : ℝ) ≤ C₀ * (lam * c₀⁻¹) ^ (1 + 1 / 250 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj.le hjl (by norm_num)) hC₀.le
      _ = C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ) * lam ^ (1 + 1 / 250 : ℝ) := by
          rw [Real.mul_rpow hl.le (by positivity)]; ring
      _ ≤ C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ) * lam ^ (1 + 1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hl hlam1.le (by norm_num)) (by positivity)
      _ ≤ R * lam ^ (1 + 1 / 2000 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl.le _)
          have : 0 ≤ C₀ / c₀ := by positivity
          change _ ≤ 1 + C₀ / c₀ + C₀ * c₀⁻¹ ^ (1 + 1 / 250 : ℝ)
          linarith only [this]
  -- powers of λ in powers of j
  have hpowP : lam ^ P ≤ E * j ^ P := lam_pow_le hl hj hC₀ h2 hP.le (by linarith only [hP])
  have hpow30 (e : ℝ) (he : 0 ≤ e) (he2 : e ≤ P + 2) :
      lam ^ (e - 30 * s * cut) ≤ E * j ^ (e - 30 * s * γ) := by
    have e1 : lam ^ (e - 30 * s * cut) = lam ^ e * lam ^ ((-(30 * (s : ℝ))) * cut) := by
      rw [← Real.rpow_add hl]; congr 1; ring
    have e2 : j ^ (e - 30 * s * γ) = j ^ e * j ^ ((-(30 * (s : ℝ))) * γ) := by
      rw [← Real.rpow_add hj]; congr 1; ring
    rw [e1, e2, hmul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lam_pow_le hl hj hC₀ h2 he he2) (Real.rpow_nonneg hj.le _)
  have hCE (C' : ℝ) (hC' : C' ≤ Cg + Co + Cf) (x : ℝ) (hx0 : 0 ≤ x) :
      C' * (E * x) ≤ (Cg + Co + Cf) * E * x := by
    rw [← mul_assoc, mul_comm C' E, mul_comm (Cg + Co + Cf) E, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' hx0) hE.le
  have hJg : Ng ≤ J := by omega
  have hJo : No ≤ J := by omega
  have hJf : Nf ≤ J := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact raw_finite hβc (graph (fun _ => false)) root deg connected _ _ Finset.univ
      (fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩)
  · refine (hg root hL hβc h12 h13 hft hBf (hmom Ng hJg) hl hlam1.le hx hcut1 hcut2 hglo hneg1
      hneg3).trans ?_
    refine (mul_le_mul_of_nonneg_left hpowP hCg.le).trans ?_
    exact hCE Cg (by linarith only [hCo, hCf]) _ (Real.rpow_nonneg hj.le _)
  · intro odd hbip hdeg
    refine ⟨?_, ?_⟩
    · apply raw_finite hβc (graph odd) root deg connected _ _ ((graph odd).parityClass true)
      intro ω A hA
      refine ⟨hA.1, fun i hi => hA.2.2 i ?_⟩
      simpa [ContactGraph.parityClass] using hi
    · refine (ho hL hβc h12 h13 hft hBf (hmom No hJo) hl hlam1.le hx hcut1 hcut2 hglo hneg1
        hneg3 odd hbip hdeg).trans ?_
      refine (mul_le_mul_of_nonneg_left hpowP hCo.le).trans ?_
      exact hCE Co (by linarith only [hCg, hCf]) _ (Real.rpow_nonneg hj.le _)
  · obtain ⟨hf1, hf2⟩ := hf hL hβc h12 h13 hft hBf (hmom Nf hJf) hl hlam1.le hx hcut1 hcut2 hglo
      hp1 hp2
    refine ⟨fun hcy => (hf1 hcy).trans ?_, fun hcy hvs => (hf2 hcy hvs).trans ?_⟩
    · refine (mul_le_mul_of_nonneg_left (hpow30 1 (by norm_num) (by linarith only [hP])) hCf.le).trans ?_
      exact hCE Cf (by linarith only [hCg, hCo]) _ (Real.rpow_nonneg hj.le _)
    · refine (mul_le_mul_of_nonneg_left (hpow30 (1 + 1 / 2000) (by norm_num) (by linarith only [hP]))
        hCf.le).trans ?_
      exact hCE Cf (by linarith only [hCg, hCo]) _ (Real.rpow_nonneg hj.le _)

end Auxiliary2701
end Z6
