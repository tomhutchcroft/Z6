module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Model.CriticalFinite
import Z6.Assembly.PhiBounds

/-!
# Early Fourier variance damping

The lattice derivative is an input, so the box truncation and uniform integrability hypotheses are
not needed.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1048

private theorem window {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : flowTime L a ≤ flowTime L b) :
    (a : ℝ) ≤ b ∧ ∀ x ∈ Icc (a : ℝ) b, ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L a ≤ flowTime L x ∧ flowTime L x ≤ flowTime L b := by
  have hf := (criticalIntensity_lt_top L hL).ne
  have hma := (Auxiliary745.mem_iff hf (x := a)).mpr ⟨a.coe_nonneg, by simpa using ha⟩
  have hmb := (Auxiliary745.mem_iff hf (x := b)).mpr ⟨b.coe_nonneg, by simpa using hb⟩
  have hs := (Auxiliary745.flowTime_strictMonoOn hL).1
  refine ⟨(hs.le_iff_le hma hmb).mp ht, fun x hx => ?_⟩
  have hmx : x ∈ Ico 0 (criticalIntensity L).toReal :=
    ⟨hma.1.trans hx.1, hx.2.trans_lt hmb.2⟩
  exact ⟨((Auxiliary745.mem_iff hf).mp hmx).2, hs.monotoneOn hma hmx hx.1, hs.monotoneOn hmx hmb hx.2⟩

private theorem conclusion {L : ℕ} (hL : 1 ≤ L) {a : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L)
    {T C D : ℝ} (hD : 0 < D) (hC : 2 * D ≤ C)
    (hi : ∀ θ, markVariance L a θ ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2))
    (hode : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      flowTime L a ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        markVariance L β θ < ⊤ ∧
        DifferentiableWithinAt ℝ A (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L A β + 1 / 2 * A β ≤ D * entryJ L ^ 2)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hlo : flowTime L a ≤ flowTime L β) (hhi : flowTime L β ≤ T)
    (θ : UnitAddTorus (Fin 6)) :
    let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    DifferentiableWithinAt ℝ A (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    timeDeriv L A β + 1 / 2 * A β ≤ C * entryJ L ^ 2 ∧
    markVariance L β θ ≤ ENNReal.ofReal
      (C * Real.exp (-(1 / 2) * (flowTime L β - flowTime L a)) * entryJ L ^ 2 * entryR L ^ 2 +
      C * entryJ L ^ 2) := by
  intro A
  obtain ⟨hf, hA, ht, _, hd⟩ := hode β hβ hlo hhi θ
  refine ⟨hA, ht, hd.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), ?_⟩
  obtain ⟨hab, hw⟩ := window hL ha hβ hlo
  have he := integrate (F := D * entryJ L ^ 2) A (flowTime L) a.coe_nonneg hab
    (by positivity) (by
      intro x hx
      obtain ⟨hxβ, hl, hu⟩ := hw x hx
      have hx0 := Real.coe_toNNReal x (a.coe_nonneg.trans hx.1)
      have h := hode x.toNNReal hxβ (by rwa [hx0]) (by rw [hx0]; exact hu.trans hhi) θ
      simpa only [hx0, timeDeriv] using h.2)
  have hc : 0 < C := by linarith
  have hinit := ENNReal.toReal_le_of_le_ofReal (by positivity) (hi θ)
  simp only [A, Real.toNNReal_coe] at he
  refine (ENNReal.ofReal_toReal hf.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (he.trans ?_))
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le).trans_eq (by ring)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

private theorem initial {L : ℕ} (hL : 1 ≤ L) {a : ℝ≥0} (ha : (a : ℝ≥0∞) < criticalIntensity L)
    (he : (a : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ))
    {W S C : ℝ} (hw : 1 ≤ W) (hs : 0 < S) (hc : S * (3 * W) ^ 2 ≤ C)
    {u v A E : ℝ≥0∞}
    (h3 : u ≤ ENNReal.ofReal (W * entryJ L * (1 + Real.log ((1 - (a : ℝ))⁻¹))))
    (h4 : v ≤ ENNReal.ofReal (W * entryJ L * chiReal L a))
    (h : A + E ≤ ENNReal.ofReal (S * (u + 2 * (v / susceptibility L a)).toReal ^ 2)) :
    A ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) := by
  have hj := entryJ_pos hL
  have hw' : 0 < W := by linarith
  have hl : 0 ≤ Real.log (entryJ L)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hj, (Auxiliary521.entryJ_lt_one hL).le⟩)
  rw [he, sub_sub_cancel, Real.log_inv, Real.log_rpow hj] at h3
  rw [Real.log_inv] at hl
  have hx : 0 ≤ 1 + -(1 / 100 * Real.log (entryJ L)) := by linarith
  have hu := error_bound ha (mul_nonneg (mul_pos hw' hj).le hx) (mul_pos hw' hj).le h3 h4
  have hu' := hu.trans (show _ ≤ 3 * W * entryJ L * entryR L by
    rw [entryR, Real.log_inv]
    linarith only [mul_nonneg (mul_pos hw' hj).le hl])
  refine (le_self_add.trans h).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ S * (3 * W * entryJ L * entryR L) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu' 2) hs.le
    _ = S * (3 * W) ^ 2 * entryJ L ^ 2 * entryR L ^ 2 := by ring
    _ ≤ _ := by gcongr

end Auxiliary1048

set_option linter.unusedVariables false in
/-- Take L large after fixing the dyadic hypothesis constants. -/
theorem entry_fourier_variance_damping_ode_of_inputs
    (h_entry_deletion_spectrum_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
        let G := flowG L β
        let err := (H + 2 * U).toReal
        let n₂ := finLift (centredD2 L β)
        H + 2 * U < ⊤ ∧ 0 < G ∧ eta2 L β < ⊤ ∧
        (volumeBiased L β fun A => ‖contactOperator L β (fun B => (n₂ B : ℂ)) A‖ₑ ^ 2) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (err / G * Real.sqrt (eta2 L β).toReal) ∧
        ∀ θ : UnitAddTorus (Fin 6),
          let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
          let X := fourierMark θ
          let N := markResidual L β θ
          let A := markVariance L β θ
          0 < phi L β θ ∧ A < ⊤ ∧
          Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
          Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
          ‖markRayleigh L β θ - Jhat * (phi L β θ / G : ℝ)‖ ≤ err / G ∧
          ‖clusterInner L β N (contactOperator L β N)‖ ≤ err * A.toReal / G ∧
          (1 / 2 ≤ G → 1 / 2 ≤ flowV L β → A + eta2 L β ≤ ENNReal.ofReal (C * err ^ 2)))
    (h_entry_pair_energy_tree_bound : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (b : (Fin 6 → ℤ) → ℝ≥0∞) (hb : ∀ z, b (-z) = b z),
      let t := contractedPairKernel L β b
      let upper := t 0 ^ 2 + 2 / susceptibility L β * ∑' z, twoPoint L β z * t z ^ 2
      volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) ≤ upper ∧
        upper ≤ 3 * (⨆ z, t z) ^ 2)
    (h_entry_positive_scale_decomposition : ∀ (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀),
      ∃ Cnorm : ℝ, 0 < Cnorm ∧
      ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C : ℝ, 0 < C ∧
      ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let χ := chiReal L β
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        c ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
        (let τγ := twoPoint L γ
         let τγ2 := τγ ⋆ᵣ₊ τγ
         (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
           ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) +
            ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
         ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)))
    (h_tree_graph_bounds : ∀ (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)),
      (∀ {k : ℕ}, 1 ≤ k → ∀ (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ),
        percolationMeasure L β {ω | ∀ i, y i ∈ cluster (closeAt U ω) r} ≤
          ∑' H : ↥(binaryHierarchies k),
            ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
              ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim r zH.1)) ∧
      (∀ x y z : Fin 6 → ℤ,
        percolationMeasure L β {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} ≤
          ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z)) ∧
      (∀ x y₁ y₂ y₃ : Fin 6 → ℤ,
        percolationMeasure L β {ω | y₁ ∈ cluster (closeAt U ω) x ∧ y₂ ∈ cluster (closeAt U ω) x ∧
            y₃ ∈ cluster (closeAt U ω) x} ≤
          ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
            (twoPoint L β (a - x) * twoPoint L β (a - y₃) * twoPoint L β (b - a) *
                twoPoint L β (b - y₁) * twoPoint L β (b - y₂) +
              twoPoint L β (a - x) * twoPoint L β (a - y₂) * twoPoint L β (b - a) *
                twoPoint L β (b - y₁) * twoPoint L β (b - y₃) +
              twoPoint L β (a - x) * twoPoint L β (a - y₁) * twoPoint L β (b - a) *
                twoPoint L β (b - y₂) * twoPoint L β (b - y₃))))
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_fourier_residual_unnormalized_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let Site := Fin 6 → ℤ
      let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
      let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
        ∑' x : Site, (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
      let s := fun b A => attach b A A
      let α := fun (b : ℝ≥0) =>
        rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
          (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
      let n := fun b A => s b A - α b * F A
      let ℓ := fun A C => s β A - attach β A (A ∪ C)
      let Hterm := fun A ω (C : clustersOff A ω) =>
        ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
      let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
      let Tterm := fun A ω (C : clustersOff A ω) =>
        ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
      let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
      let μ := percolationMeasure L β
      let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
      let Y := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
          finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
      let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
      (∀ A,
        (∀ᵐ ω ∂μ, Summable (Hterm A ω) ∧ Summable (Tterm A ω)) ∧
        Integrable (fun ω => ∑' C, Hterm A ω C) μ ∧ Integrable (fun ω => ∑' C, Tterm A ω C) μ) ∧
      Integrable (fun ω => finLift (fun A => ‖n β A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
      Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
      Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ ∧
      Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift F (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ ∧
      (∀ f ∈ ({H, Tn} : Set (Finset Site → ℂ)),
        Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift f (cluster ω 0)) /
          (a (cluster ω 0) : ℂ)) μ) ∧
      rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift F A) = 0 ∧
      Y < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => V b.toNNReal)
        (2 * (α β).re * V β +
          3 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re -
          2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re +
          Y.toReal / 2) (Set.Ici 0) (β : ℝ))
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
      (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K3 := fun β =>
        let τ := twoPoint L β
        J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      let K4 := fun β =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      te ≤ T →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
        c₀ ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
        (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
        |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
        (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
      (∀ θ, markVariance L βe θ ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2)) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        DifferentiableWithinAt ℝ A (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L A β + c * A β ≤ C * entryJ L ^ 2 ∧
        markVariance L β θ ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 2 +
          C * entryJ L ^ 2) := by
  obtain ⟨S, hS, spec⟩ := h_entry_deletion_spectrum_bounds
  obtain ⟨W, hW, walk⟩ := h_entry_walk_initial_bounds
  obtain ⟨N, hN, dyadic⟩ := h_entry_positive_scale_decomposition c₀ C₀ hc₀ hC₀
  obtain ⟨_, _, scales⟩ := dyadic 1 1 1 1 1 le_rfl (by decide) le_rfl (by decide)
    le_rfl (by decide)
  -- Integrating at rate 1/2 doubles the forcing constant. Choose C before L and T.
  let D := 1728 * C₀ ^ 2 + 4 * N
  let C := max (S * (3 * W) ^ 2) (2 * D)
  have hD : 0 < D := by unfold D; positivity
  have hC : 2 * D ≤ C := le_max_right _ _
  have hj := (Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).const_mul C₀
  rw [mul_zero] at hj
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    (hj.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))))
  refine ⟨1 / 2, C, by norm_num, by linarith only [hC, hD], L₀,
    (hL₀ L₀ le_rfl).1, ?_⟩
  intro L hL' T βe te J K3 K4 heT history window
  obtain ⟨hL, hsmall⟩ := hL₀ L hL'
  have hj0 := entryJ_pos hL
  have hj1 := Real.rpow_lt_one hj0.le (Auxiliary521.entryJ_lt_one hL)
    (by norm_num : (0 : ℝ) < 1 / 100)
  have he : (βe : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hj1.le)
  have he0 : 0 < (βe : ℝ) := he.symm ▸ sub_pos.mpr hj1
  obtain ⟨heβ, _, _, _, _, _, _, _, _, _, h3e, h4e, _⟩ := walk L hL βe le_rfl
  -- The walk controls the initial spectral error by 3 W j R.
  have hi (θ) : markVariance L βe θ ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) := by
    obtain ⟨hg, hv, _⟩ := window βe heβ le_rfl heT
    have hinit := ((spec L hL βe heβ).2.2.2.2 θ).2.2.2.2.2.2
    exact Auxiliary1048.initial hL heβ he hW hS (le_max_left _ _) h3e h4e
      (hinit (by linarith only [hg]) (by linarith only [hv]))
  refine ⟨hi, Auxiliary1048.conclusion hL heβ hD hC hi ?_⟩
  intro β hβ hlo hhi θ A
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hp : 0 < (β : ℝ) := he0.trans_le (Auxiliary1048.window hL heβ hβ hlo).1
  have hc : chiReal L β ≤ Real.exp T := (exp_flowTime hb).symm.trans_le
    (Real.exp_le_exp.mpr hhi)
  have h4 := (history β hβ (one_le_chiReal hb) hc).2.2.2
  -- Restrict the full history to this susceptibility for the K₂ K₃² sum.
  have hk := (scales L hL β hβ
    (fun γ hγ h1 hle => history γ hγ h1 (hle.trans hc))).2.2.2.2.2.2
  obtain ⟨hg, _, hgv, h3⟩ := window β hβ hlo hhi
  have hgr : -(1 / 100) ≤ gRate L β :=
    (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hgv)).1
  have herr := Auxiliary1048.error_bound hβ (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (mul_pos hC₀ hj0).le h3 h4
  change C₀ * entryJ L < 1 / 1000 at hsmall
  obtain ⟨_, hA, _, _, hr, ht, _⟩ := (spec L hL β hβ).2.2.2.2 θ
  obtain ⟨hφ, hφ', _⟩ := phi_bounds hL hβ θ
  obtain ⟨hr', ht'⟩ := Auxiliary1048.spectral hg hφ hφ' (Auxiliary214.norm_Jhat_le hL θ)
    (herr.trans (by linarith only [hsmall])) ENNReal.toReal_nonneg hr ht
  have hd := (h_fourier_residual_unnormalized_derivative L hL β hβ θ).2.2.2.2.2.2.2.2
  -- The pair energy controls the mixed row, the two trees the square.
  have ode := Auxiliary1048.pointwise hL hβ hp θ
    (fun U => (h_tree_graph_bounds L β U).2.1)
    (fun b h => (h_entry_pair_energy_tree_bound L β hβ b h).1.trans
      (h_entry_pair_energy_tree_bound L β hβ b h).2)
    hg hgr hA hr' ht' (mul_pos hC₀ hj0).le (mul_nonneg hN.le (sq_nonneg (entryJ L))) h4 hk hd
  refine ⟨hA, ode.1, ode.2.1, ode.2.2.1, ode.2.2.2.trans_eq ?_⟩
  unfold D
  ring

end Z6
