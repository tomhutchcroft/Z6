module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelOnHistoryAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelOnHistoryAux2
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelOnHistoryAux3
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux2
import Z6.Assembly.MomentGenerator
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Compression of the two-frequency marked kernel on a history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- The three smallness conditions on the scale j used below hold for all small j. -/
private theorem small_j (C₀ : ℝ) :
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℝ, 0 < j → j < j₀ →
      C₀ * j ≤ 1 ∧ C₀ * j * (1 / 64 * Real.log (1 / j)) ≤ 1 / 2 ∧
        C₀ * j ≤ j ^ (7 / 128 : ℝ) / 6 := by
  have h1 : ∀ᶠ j in 𝓝[>] (0 : ℝ), C₀ * j < 1 := by
    have : Tendsto (fun j : ℝ => C₀ * j) (𝓝[>] 0) (𝓝 (C₀ * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by simp)
  have h2 : ∀ᶠ j in 𝓝[>] (0 : ℝ), -(C₀ / 64) * (Real.log j * j ^ (1 : ℝ)) < 1 / 2 := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).const_mul (-(C₀ / 64))
    exact this.eventually_lt_const (by simp)
  have h3 : ∀ᶠ j in 𝓝[>] (0 : ℝ), C₀ * j ^ (121 / 128 : ℝ) < 1 / 6 := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (121 / 128 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
    have : Tendsto (fun j : ℝ => C₀ * j ^ (121 / 128 : ℝ)) (𝓝[>] 0) (𝓝 (C₀ * 0 ^ (121 / 128 : ℝ))) :=
      (hc.tendsto.const_mul C₀).mono_left nhdsWithin_le_nhds
    refine this.eventually_lt_const ?_
    rw [Real.zero_rpow (by norm_num)]
    norm_num
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and (h2.and h3))
  refine ⟨min u (1 / 2), ⟨lt_min hu (by norm_num), by
    exact (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro j hj hju
  obtain ⟨e1, e2, e3⟩ := hsub ⟨hj, hju.trans_le (min_le_left _ _)⟩
  refine ⟨e1.le, ?_, ?_⟩
  · have : C₀ * j * (1 / 64 * Real.log (1 / j)) = -(C₀ / 64) * (Real.log j * j ^ (1 : ℝ)) := by
      rw [Real.rpow_one, show Real.log (1 / j) = - Real.log j by rw [one_div, Real.log_inv]]
      ring
    rw [this]
    exact e2.le
  · have hj7 : 0 < j ^ (7 / 128 : ℝ) := Real.rpow_pos_of_pos hj _
    have : j = j ^ (121 / 128 : ℝ) * j ^ (7 / 128 : ℝ) := by
      rw [← Real.rpow_add hj]; norm_num
    calc C₀ * j = (C₀ * j ^ (121 / 128 : ℝ)) * j ^ (7 / 128 : ℝ) := by rw [mul_assoc, ← this]
      _ ≤ (1 / 6) * j ^ (7 / 128 : ℝ) := mul_le_mul_of_nonneg_right e3.le hj7.le
      _ = _ := by ring

set_option linter.unusedVariables false in
/-- The stopped conclusion is kept with every lambda replaced by j. -/
theorem compressed_two_frequency_marked_kernel_on_history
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
        let j := j
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (j ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C ^ 2 * j ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C * b) ^ 2 * j ^ (1 / 288 : ℝ)) * sq v := by
  intro M
  let CC : ℝ := 8 * C₀ + 4 + 8 * 3 * C₀ + 4 * 3 * C₀
  have hCC : 0 < CC := by dsimp only [CC]; positivity
  let D : ℝ := 2 * (CC + 1)
  let Jc : ℝ := (D + 2 * (D + CC)) * CC
  let C' : ℝ := 2 * (Jc + 1) + CC
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJ : 0 ≤ Jc := by dsimp only [Jc]; positivity
  have hC' : CC ≤ C' := by dsimp only [C']; linarith only [hJ]
  obtain ⟨j₀, hj₀, hsm⟩ := small_j C₀
  refine ⟨1, le_rfl, 1, one_pos, C', hCC.trans_le hC', j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hblock hsmall βa hβa hβaT β hβ hgap
  have hj1 : j < 1 := hjj.trans hj₀.2
  obtain ⟨hC₀le, hsm₁, hsm₂⟩ := hsm j hj hjj
  have hS : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → flowTime L x ∈ Set.Icc a b →
      1 / 2 ≤ (x : ℝ) ∧ |uRate L x| ≤ C₀ * j ∧ eta1 L x ≤ ENNReal.ofReal (C₀ * j) := by
    intro x hxc hxT
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -, -, h12, -⟩ := hblock x ⟨hxc, hxT⟩
    refine ⟨h12, ?_, ?_⟩
    · refine le_trans ?_ h8
      linarith only [abs_nonneg (gRate L x), abs_nonneg (vRate L x),
        abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)]
    · exact (le_self_add.trans le_self_add).trans h9
  obtain ⟨hβc, hβT⟩ := hβ
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, -, -, -, -, -, -, h19, -, -, h22, -, -, -, -, -⟩ :=
    hblock β ⟨hβc, hβT⟩
  have hvar : ∀ θ, markVariance L β θ ≤ ENNReal.ofReal (C₀ * j) := fun θ =>
    (le_iSup (markVariance L β) θ).trans (le_add_self.trans h9)
  have hη : eta1 L β ≤ 1 :=
    ((le_self_add.trans le_self_add).trans h9).trans (ENNReal.ofReal_le_one.mpr hC₀le)
  have hphil := Aux10H.phi_lower (L := L) (β := β) hL hC₀ hj hj1 hsm₁ hsm₂ hS hβa.1 hβaT hab hβc hβT
    (by linarith only [hgap])
  have hcon := Auxiliary2699.contraction_first (L := L) (β := β) (A := 3) (B := C₀) (D := C₀) (E := C₀)
    (d := j) (by norm_num) hC₀ hC₀ hC₀ hL hβc hj hj1.le hvar
    (by
      have hbd : volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β := by
        simpa only [mul_one, one_mul] using!
          volumeBiased_boundaryOverlapWeight_mul hβc (fun _ => 1) (fun _ _ => rfl)
      exact hbd.le.trans h22)
    (fun θ hk => (hphil θ hk).trans (by
      rw [show (2 : ℝ) * 3 = 6 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num)) (by norm_num)))
    (fun θ hk => Auxiliary2699.block_of_bounds hβc (τ := C₀ * j ^ (1 / 288 : ℝ)) (by positivity)
      (Or.inr ((h19 θ).1 hk)))
  have hker := Auxiliary2975.PositiveTwoContactKernelAndBoundary.fixed_time_kernel hL hβc
    (moment_generator hL hβc).2.1 hη
    (Auxiliary2975.PositiveTwoContactKernelAndBoundary.blockOne_energy hβc ((h19 0).2.2))
    (by simpa only [mul_one, one_mul] using!
      volumeBiased_boundaryOverlapWeight_mul hβc (fun _ => 1) (fun _ _ => rfl))
  obtain ⟨-, -, hsym, hrow, -, -, hkernel⟩ := hker
  let ac := ENNReal.ofReal (j ^ (1 / 100 : ℝ))
  let e := j ^ (1 / 576 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg hj.le _
  have he₁ : e ≤ 1 := Real.rpow_le_one hj.le hj1.le (by norm_num)
  have hep : e ^ 2 = j ^ (1 / 288 : ℝ) := by
    rw [show e ^ 2 = e ^ (2 : ℝ) from (Real.rpow_natCast e 2).symm, ← Real.rpow_mul hj.le]
    norm_num
  have ha : ac ≤ ENNReal.ofReal e :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num))
  have hnear0 : torusFreqNorm (0 : Auxiliary1208.Freq) * corrLength L β ≤ 2 * j ^ (-1 / 128 : ℝ) := by
    simp only [torusFreqNorm, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_mul]
    positivity
  have hE (θ : Auxiliary1208.Freq) (ht : torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-1 / 128 : ℝ))
      (v : Auxiliary1208.Mark) (hv : v ∈ clusterHilbert L β θ) :
      Auxiliary1208.sq L β (fun A => contactOperator L β (Auxiliary1208.cut L β ac v) A -
        Auxiliary1208.rankRight L β ac θ v A) ≤
        ENNReal.ofReal ((CC * e) ^ 2) * Auxiliary1208.sq L β v := by
    rw [mul_pow, hep]
    rw [show ((-1 : ℝ) / 128) = -(1 / 128) by norm_num] at ht
    exact hcon θ ht v hv
  have hW {θ : Auxiliary1208.Freq} (v : Auxiliary1208.Mark) (hv : v ∈ clusterHilbert L β θ) :
      Auxiliary1208.n L β (contactOperator L β (Auxiliary1208.cut L β ac v)) ≤ D * Auxiliary1208.n L β v :=
    Auxiliary1208.uniform_contact hL hβc hCC.le he he₁ (hE 0 hnear0) hv
  constructor
  · intro θ ht v hv
    apply (hE θ ht v hv).trans
    rw [mul_pow, hep]
    gcongr
  · intro θ₁ θ₂ ht₁ ht₂ f b hfc hf v hv
    let Q := Auxiliary1208.cut L β ac
    let u := normalizedMark L β
    let r := markRayleigh L β
    let B (g : Auxiliary1208.Mark) := Q (markedBlock L β (fun _ E _ _ => f E) (Q g))
    let P (g : Auxiliary1208.Mark) := Q (contactOperator L β (fun A =>
      f A * contactOperator L β (Q g) A))
    let R (g : Auxiliary1208.Mark) : Auxiliary1208.Mark := fun A =>
      r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun E => f E * u θ₂ E) * Q (u θ₁) A *
        clusterInner L β (Q (u θ₂)) g
    change Auxiliary1208.sq L β (fun A => B v A - R v A) ≤
      ENNReal.ofReal ((C' * b) ^ 2 * j ^ (1 / 288 : ℝ)) * Auxiliary1208.sq L β v
    open Auxiliary1208 in
    (
      have hf' (A : Shape) : ‖f A.1‖ ≤ b := hf A.1 A.2
      have hbounded (w : Mark) (hw : w ∈ clusterHilbert L β θ₂) (m : ℝ≥0)
          (hwm : ∀ A : Shape, ‖Q w A.1‖ ≤ m) :
          sq L β (fun A => B w A - R w A) ≤
            ENNReal.ofReal ((C' * b * e) ^ 2) * sq L β w := by
        obtain ⟨hdom, hid⟩ := hkernel θ₁ θ₂ f (Q w) b m (fun A => ⟨hf' A, hwm A⟩) hfc
          (cut_cov ac hw.1)
        let Y : Mark := fun A => B w A - P w A
        have hy : sq L β Y ≤ ((b : ℝ≥0∞) * ac) ^ 2 * sq L β w := by
          refine boundary_sq hβc ac b _ _ w Y
            (fun A C => congrArg Complex.re (hsym A C).2.2) (fun A C => (hdom A C).2.2) hrow ?_
          intro A
          dsimp only [Y, B, P, Q, cut]
          by_cases hg : boundaryOverlapWeight L β A.1 ≤ ac
          · simp only [hg, ite_true]
            rw [(hid A).2]
            ring
          · simp [hg]
        have hy' : sq L β Y ≤ ENNReal.ofReal (((b : ℝ) * e) ^ 2) * sq L β w := by
          refine hy.trans ?_
          rw [ENNReal.ofReal_pow (mul_nonneg b.coe_nonneg he), ENNReal.ofReal_mul b.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
          gcongr
        have hpr := product_compression hL hβc (a := ac) hD (mul_nonneg hCC.le he) hW
          (hE θ₁ ht₁) (hE θ₂ ht₂) hCC.le (by simpa using mul_le_mul_of_nonneg_left he₁ hCC.le)
          hf' hfc hw
        have hp : sq L β (fun A => P w A - R w A) ≤ ENNReal.ofReal ((Jc * b * e) ^ 2) * sq L β w := by
          refine hpr.trans_eq ?_
          dsimp [Jc]
          congr 3
          ring
        obtain ⟨hyf, hyn⟩ := nsq_le_mul (mul_nonneg b.coe_nonneg he) hw.2 hy'
        obtain ⟨hpf, hpn⟩ := nsq_le_mul (by positivity : 0 ≤ Jc * b * e) hw.2 hp
        have hsplit : (fun A => Y A + (P w A - R w A)) = fun A => B w A - R w A := by
          funext A
          dsimp [Y]
          ring
        have hadd := n_add hβc hyf hpf
        rw [hsplit] at hadd
        apply sq_le_of_n_le hadd.1 hw.2
        calc
          _ ≤ 2 * (b * e * n L β w + Jc * b * e * n L β w) :=
            hadd.2.trans (mul_le_mul_of_nonneg_left (add_le_add hyn hpn) (by norm_num))
          _ = (2 * (Jc + 1) * b * e) * n L β w := by ring
          _ ≤ _ := by
            gcongr
            dsimp [C']
            linarith
      have hclip (k : ℕ) : sq L β (clip k v) ≤ sq L β v := by
        apply Auxiliary265.volumeBiased_mono'
        intro A
        apply pow_le_pow_left' _ 2
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (clip_le k v A)
      have hQc (k : ℕ) : Q (clip k v) = clip k (Q v) := by
        funext A
        by_cases h : boundaryOverlapWeight L β A ≤ ac <;> simp only [Q, cut, clip_apply, h, ite_true, ite_false, norm_zero, Nat.cast_nonneg]
      have hQv : sq L β (Q v) < ⊤ := (cut_le ac v).trans_lt hv.2
      rw [← hep, ← mul_pow]
      apply sq_limit hβc (v := fun k A => B (clip k v) A - R (clip k v) A)
      · intro A _
        have hBl : Tendsto (fun k => B (clip k v) A.1) atTop (𝓝 (B v A.1)) := by
          change Tendsto (fun k => if boundaryOverlapWeight L β A.1 ≤ ac then
            markedBlock L β (fun _ E _ _ => f E) (Q (clip k v)) A.1 else 0) atTop
            (𝓝 (if boundaryOverlapWeight L β A.1 ≤ ac then
              markedBlock L β (fun _ E _ _ => f E) (Q v) A.1 else 0))
          by_cases h : boundaryOverlapWeight L β A.1 ≤ ac
          · simp only [h, ite_true, hQc]
            exact block_clip_tendsto hL hβc hf' (cut_cov ac hv.1) hQv A
          · simp [h]
        have hRl : Tendsto (fun k => R (clip k v) A.1) atTop (𝓝 (R v A.1)) :=
          tendsto_const_nhds.mul (clip_inner hβc
            ((cut_le ac (u θ₂)).trans_lt ((mark_fin hβc θ₂).trans_lt ENNReal.one_lt_top)) hv.2)
        exact hBl.sub hRl
      · intro k
        refine (hbounded (clip k v) ⟨clip_cov hv.1 k, (hclip k).trans_lt hv.2⟩ (k : ℝ≥0) ?_).trans ?_
        · intro A
          by_cases h : boundaryOverlapWeight L β A.1 ≤ ac
          · simpa [Q, cut, h] using clip_bound k v A.1
          · simp [Q, cut, h]
        · exact mul_le_mul_right (hclip k) _)

end Z6
