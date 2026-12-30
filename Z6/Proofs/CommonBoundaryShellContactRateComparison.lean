module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Proofs.CommonBoundaryShellContactRateComparisonAux

/-! # Common-boundary shell contact rates -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary101.CommonBoundaryShellContact

set_option linter.unusedVariables false in
/-- The quotient `c₀` is continued by its value one at rate zero. The dyadic fraction and its double
determine the two earlier intensities. -/
theorem common_boundary_shell_contact_rate_comparison_of_inputs
    (h_future_volume_exterior_formula : ∀
      (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
      (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
      (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let Δ := (βt : ℝ) - βs
      let θ := chiReal L βs / chiReal L βt
      let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
      let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
        ∂percolationMeasure L βt
      total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
      (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
      ∀ w : Site → ℂ,
        (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
        (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
        (∀ᵐ ω ∂percolationMeasure L βt,
          (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
            Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
        Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
        Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
          (percolationMeasure L βt) ∧
        (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
          (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
            ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt))
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) =>
          (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
        (∀ f : Set Site → ℝ≥0∞, Measurable f →
          (∀ A : Finset Site, A.Nonempty →
            Ppos βs βt 0 A = 0 ∧
            (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
            ∀ g : Set Site → ℝ≥0∞, Measurable g →
              Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
          (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
            Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
          volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
        (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
          Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
          (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
            ∫ q, f q.1 ∂rootedLaw L βt) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
          MemLp (fun q => f q.1) p (rootedLaw L βt) →
          (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
            Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
              (seedLaw βs βt)) ∧
          eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
            Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
        (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
          let X := fourierMark θ
          let J := fun b : ℝ =>
            (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
              Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
          (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
              (seedLaw βs b)) ∧
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
            ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
          (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
          ∀ A : Finset Site, A.Nonempty →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
              (seedLaw βs βt) ∧
            HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
              (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
            let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
          let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          eLpNorm e 2 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (hA : 0 < A)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let x := chiReal L β
          let d := flowLambda L β
          ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
          ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
            (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
              (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let D := attachRate L β 1
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
        let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
              ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        ∀ j : ℕ, rstar ≤ r j →
        let ρ := r j
        ∀ β₁ β₂ : ℝ≥0,
          (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
          chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
          ∀ (C : Finset (Fin 6 → ℤ)), C.Nonempty → R ρ / 4 < (C.card : ℝ) → (C.card : ℝ) ≤ R ρ →
          let v₁ := (β : ℝ) - (β₁ : ℝ)
          let v₂ := (β : ℝ) - (β₂ : ℝ)
          let k₁ := v₁ * G * ρ * x
          let k₂ := v₂ * G * (2 * ρ) * x
          let S₁ := (S β₁ C).toReal
          let S₂ := (S β₂ C).toReal
          S β₁ C < ⊤ ∧ S β₂ C < ⊤ ∧
          seedSpatialMoment L β₁ β 0 C = ENNReal.ofReal (ρ + k₁ * S₁) ∧
          seedSpatialMoment L β₂ β 0 C = ENNReal.ofReal (2 * ρ + k₂ * S₂) ∧
          0 ≤ S₁ ∧ S₁ ≤ S₂ ∧ S₂ ≤ D C ∧
          1 / 2 ≤ k₁ ∧ 1 / 2 ≤ k₂ ∧
          |1 - ρ - k₁| ≤ C₁ * d * Real.log (1 / ρ) ∧
          |1 - 2 * ρ - k₂| ≤ C₁ * d * Real.log (1 / ρ) ∧
          (∀ y : ℝ, ρ < y → 1 / 5 ≤ 1 - c₀fun (v₁ * G * x * y)) ∧
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
            (∀ y : ℝ, ℓ < y → y ≤ ρ →
              ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y ∧
              v₁ * G * x * y ≤ 1 ∧ v₂ * G * x * y ≤ 1 ∧
              ℓ / (8 * Real.exp 1 * ρ) ≤ c₀fun (v₂ * G * x * y) - c₀fun (v₁ * G * x * y)) ∧
            H (Set.Ioi (ENNReal.ofReal ℓ)) C ≤
              ENNReal.ofReal (8 * Real.exp 1 * (ρ / ℓ) * (S₂ - S₁) + 5 * (D C - S₁)) ∧
            H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 ≤
              ENNReal.ofReal (C₁ * (ρ / ℓ) ^ 2 * ((S₁ - 1) ^ 2 + (S₂ - 1) ^ 2) +
                C₁ * (D C - 1) ^ 2) := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, _, _, Nw, hwindow⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Nb, hbeta⟩ :=
    h_beta_difference_on_common_boundary_window (3 / 5) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := shell_scale_small Cw
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (2 * (Ct / η)))
  let B := 3 * (8 * Real.exp 1 + 5) ^ 2
  let C₁ := max 16 B
  refine ⟨C₁, max 1 (max Nw (max Nb Ne)), ?_⟩
  intro L hL T hist β hβ hβs hβT G x d D Y H R rstar r c₀fun S j hj ρ
  simp only [max_le_iff] at hL
  obtain ⟨hL₁, hNw, hNb, hNe'⟩ := hL
  obtain ⟨_, htrack, hscale⟩ := hwindow L hNw T hist
  have hβhalf : entryS0 L / 2 ≤ flowTime L β := by
    have he : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
    linarith only [he, hβs]
  obtain ⟨hβlo, _, htime, hGlo, _⟩ := hscale β hβ hβhalf hβT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith only [hβlo]) hβ'
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGlo
  have hη' : d < η := by
    have hlog := hNe L hNe'
    rw [entryS0_eq] at hβhalf
    have hh : Ct / η < flowTime L β := by
      nlinarith only [hlog, hβhalf, sq_nonneg (Real.log (rangeCount L))]
    exact lt_of_mul_lt_mul_left ((div_lt_div_iff₀ hη hd).mp (hh.trans_le htime)) hCt.le
  have hε := hsmall d hd hη'
  have hρ : 0 < ρ := by dsimp [ρ, r]; positivity
  have hρ₈ : ρ ≤ 1 / 8 := by
    dsimp [ρ, r]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  -- The uniform window error gives the lower bound on each k. The local log slope
  -- controls the error on the shorter interval from the shell back to β.
  have rate (t : ℝ) (htρ : ρ ≤ t) (ht₄ : t ≤ 1 / 4) (htd : rstar ≤ t) (b : ℝ≥0)
      (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbs : entryS0 L / 2 ≤ flowTime L b)
      (hχb : chiReal L b = t * x) :
      let k := ((β : ℝ) - (b : ℝ)) * G * t * x
      b < β ∧ k ≤ 1 ∧ 1 - t - 1 / 8 ≤ k ∧ |1 - t - k| ≤ C₁ * d * Real.log (1 / ρ) := by
    intro k
    have ht := hρ.trans_le htρ
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    have hbβ : (b : ℝ) < β := by
      by_contra! he
      have hm := shell_chi_mono he hb'
      rw [hχb] at hm
      exact (mul_lt_of_lt_one_left hx (by linarith only [ht₄])).not_ge hm
    have hbf : (0 : ℝ) < b := by
      have := (hscale b hb hbs ((shell_time_mono hbβ.le hβ').trans hβT)).1
      linarith
    have hupper := (hbeta L hNb T hist β hβ hβhalf hβT t htd ht
      (by linarith only [ht₄]) b hb hbs hχb).2
    have hk₁ : k ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < G * t * x by positivity)).mp hupper
      simpa only [k, mul_assoc] using h
    have hsub (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : ENNReal.ofReal u < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hu.2).trans_lt hβ'
    have hstart (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : entryS0 L / 2 ≤ flowTime L u :=
      hbs.trans (shell_time_mono hu.1 (hsub u hu))
    have hend (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : flowTime L u ≤ T :=
      (shell_time_mono hu.2 hβ').trans hβT
    have hpos (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : 0 < flowLambda L u :=
      flowLambda_pos hL₁ (hbf.trans_le hu.1) (hsub u hu)
    have hg (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : 0 < flowG L u := by
      have hu' : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (hbf.le.trans hu.1)
      have hh := (hscale u.toNNReal (hsub u hu) (by rw [hu']; exact hstart u hu)
        (by rw [hu']; exact hend u hu)).2.2.2.1
      rw [hu'] at hh
      exact (mul_pos hc (Real.rpow_pos_of_pos (hpos u hu) _)).trans_le hh
    have hwidth : flowTime L β - flowTime L b = Real.log (1 / t) := by
      rw [flowTime, flowTime, hχb, Real.log_mul ht.ne' hx.ne', one_div, Real.log_inv]
      change Real.log x - (Real.log t + Real.log x) = _
      ring
    have htimeb : flowTime L β - flowTime L b ≤ Real.log (1 / d) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hd (3 / 5 : ℝ)) htd
      change Real.log (d ^ (3 / 5 : ℝ)) ≤ Real.log t at hl
      rw [Real.log_rpow hd] at hl
      have htlog := Real.log_nonpos ht.le (by linarith only [ht₄] : t ≤ 1)
      rw [hwidth, one_div, Real.log_inv, one_div, Real.log_inv]
      linarith only [hl, htlog]
    have hcompare (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) :
        flowLambda L u ≤ 2 * d ∧ |flowG L u / G - 1| ≤ Cw * d * Real.log (1 / d) := by
      have huNN : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (hbf.le.trans hu.1)
      have hh := (htrack β hβ hβs hβT).2.2.2.1 u.toNNReal
        (NNReal.coe_le_coe.mp (by rw [huNN]; exact hu.2)) (by
          rw [huNN, one_mul]
          exact (sub_le_sub_left (shell_time_mono hu.1 (hsub u hu)) _).trans htimeb)
      exact ⟨by simpa only [huNN] using hh.1, by simpa only [huNN] using hh.2.1⟩
    have hgrate (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : 0 < -gRate L u ∧ -gRate L u ≤ 8 * d := by
      have h := (hist.1.2.2.2 u (hbf.le.trans hu.1) (hsub u hu) (hstart u hu) (hend u hu)).1
      obtain ⟨hl, hh⟩ := abs_le.mp h
      have h₁ : gRate L u < 0 := by
        have hneg : gRate L u / flowLambda L u < 0 := by linarith only [hh, hδ]
        simpa only [zero_mul] using (div_lt_iff₀ (hpos u hu)).mp hneg
      have h₂ : -4 * flowLambda L u ≤ gRate L u :=
        (le_div_iff₀ (hpos u hu)).mp (by linarith only [hl, hδ])
      exact ⟨neg_pos.mpr h₁, by linarith only [h₂, (hcompare u hu).1]⟩
    obtain ⟨u, hu, he⟩ := shell_intensity_rate hbβ hbf hβ' ht hχb hg
    have hu' := Ioo_subset_Icc_self hu
    have hdist := (hcompare u hu').2
    obtain ⟨z, hz, hsec⟩ := shell_logG_secant hu.2 (hbf.trans hu.1) fun z hz =>
      neg_ne_zero.mp (hgrate z ⟨hu.1.le.trans hz.1, hz.2⟩).1.ne'
    have hz' : z ∈ Icc (b : ℝ) β := ⟨(hu.1.trans hz.1).le, hz.2.le⟩
    let A := flowG L u / G
    have hA : 0 < A := div_pos (hg u hu') hG
    have hA₂ : A ≤ 2 := by
      have h := (abs_le.mp (hdist.trans hε)).2
      change A - 1 ≤ 1 / 8 at h
      linarith only [h]
    have hlogA : Real.log A = (flowTime L β - flowTime L u) * (-gRate L z) := by
      rw [Real.log_div (hg u hu').ne' hG.ne']
      exact hsec
    have hw₀ : 0 ≤ flowTime L β - flowTime L u := sub_nonneg.mpr (shell_time_mono hu.2.le hβ')
    have hwρ : flowTime L β - flowTime L u ≤ Real.log (1 / ρ) := by
      refine (sub_le_sub_left (shell_time_mono hu.1.le (hsub u hu')) _).trans ?_
      rw [hwidth]
      exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hρ htρ)
    have hlogA₀ : 0 ≤ Real.log A := by rw [hlogA]; exact mul_nonneg hw₀ (hgrate z hz').1.le
    have hA₁ : 1 ≤ A := (Real.log_le_log_iff zero_lt_one hA).mp (by simpa using hlogA₀)
    have hlogA₈ : Real.log A ≤ 8 * d * Real.log (1 / ρ) := by
      rw [hlogA]
      calc
        _ ≤ (flowTime L β - flowTime L u) * (8 * d) :=
          mul_le_mul_of_nonneg_left (hgrate z hz').2 hw₀
        _ ≤ Real.log (1 / ρ) * (8 * d) := mul_le_mul_of_nonneg_right hwρ (by positivity)
        _ = _ := by ring
    have hfine : |A - 1| ≤ C₁ * d * Real.log (1 / ρ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hA₁)]
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hA) hA.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hA.ne'] at h
      calc
        _ ≤ A * Real.log A := h
        _ ≤ 2 * Real.log A := mul_le_mul_of_nonneg_right hA₂ hlogA₀
        _ ≤ 2 * (8 * d * Real.log (1 / ρ)) := mul_le_mul_of_nonneg_left hlogA₈ (by norm_num)
        _ = 16 * (d * Real.log (1 / ρ)) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hd.le (hw₀.trans hwρ))
    have hk₀ : 0 ≤ k := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hbβ.le) hG.le) ht.le) hx.le
    have herr : |1 - t - k| = k * |A - 1| := by
      change 1 - t = k * A at he
      rw [show 1 - t - k = k * (A - 1) by rw [he, mul_sub, mul_one], abs_mul, abs_of_nonneg hk₀]
    have hle : |1 - t - k| ≤ |A - 1| := by
      rw [herr]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ (abs_nonneg (A - 1))
    exact ⟨NNReal.coe_lt_coe.mp hbβ, hk₁, by linarith only [(abs_le.mp (hle.trans (hdist.trans hε))).2],
      hle.trans hfine⟩
  intro β₁ β₂ hβ₁ hβ₂ hβ₁s hβ₂s hχ₁ hχ₂ C hC _ _ v₁ v₂ k₁ k₂ S₁ S₂
  obtain ⟨hb₁, hk₁hi, hk₁lo, herr₁⟩ := rate ρ le_rfl (by linarith) hj β₁ hβ₁ hβ₁s hχ₁
  obtain ⟨hb₂, hk₂hi, hk₂lo, herr₂⟩ :=
    rate (2 * ρ) (by linarith) (by linarith) (hj.trans (by linarith)) β₂ hβ₂ hβ₂s hχ₂
  have hk₁' : 3 / 4 ≤ k₁ := by linarith only [hρ₈, hk₁lo]
  have hk₂' : 1 / 2 ≤ k₂ := by linarith only [hρ₈, hk₂lo]
  have hv₂ : 0 ≤ v₂ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hb₂.le)
  have hgx : 0 < G * x := mul_pos hG hx
  have hgap : 1 / 4 ≤ (v₁ * G * x - v₂ * G * x) * ρ := by
    have he : (v₁ * G * x - v₂ * G * x) * ρ = k₁ - k₂ / 2 := by dsimp [k₁, k₂]; ring
    rw [he]
    linarith only [hk₁', hk₂hi]
  have hv₁₂ : v₂ ≤ v₁ := by
    have h := (le_of_lt (show 0 < (v₁ * G * x - v₂ * G * x) * ρ by linarith only [hgap]))
    rw [← sub_mul, ← sub_mul, mul_assoc, mul_assoc] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (by positivity))
  let n := ENNReal.ofReal (G * x * C.card)
  obtain ⟨hDfin, hD⟩ := shellRow_one hL₁ hβ C hG hC
  have hS₁₂ : S β₁ C ≤ S β₂ C := shellRow_mono fun w _ => shellWeight_le hv₁₂ w
  have hS₂D : S β₂ C ≤ shellRow L β C n (fun _ => 1) := shellRow_mono fun w _ => shellWeight_le_one hv₂ w
  have hS₂fin := hS₂D.trans_lt hDfin
  have hS₁fin := hS₁₂.trans_lt hS₂fin
  have hS₁₂' : S₁ ≤ S₂ := ENNReal.toReal_mono hS₂fin.ne hS₁₂
  have hS₂D' : S₂ ≤ D C := (ENNReal.toReal_mono hDfin.ne hS₂D).trans_eq hD
  have hvolume (b : ℝ≥0) (hb : b ≤ β) (t : ℝ) (ht : chiReal L b = t * x) :
      seedSpatialMoment L b β 0 C =
        ENNReal.ofReal (t + ((β : ℝ) - (b : ℝ)) * G * t * x * (S b C).toReal) := by
    have h := h_future_volume_exterior_formula L hL₁ b β hb hβ C hC
    exact shell_future_volume hx ht hC hG hb h.2.1 h.2.2.1
  have hlarge (y : ℝ) (hy : ρ < y) : 1 / 5 ≤ 1 - c₀fun (v₁ * G * x * y) := by
    apply shellKernel_large
    have h := mul_le_mul_of_nonneg_left hy.le (show 0 ≤ v₁ * G * x by
      exact mul_nonneg (mul_nonneg (hv₂.trans hv₁₂) hG.le) hx.le)
    change (3 / 4 : ℝ) ≤ v₁ * G * ρ * x at hk₁'
    linarith only [hk₁', h, show v₁ * G * x * ρ = v₁ * G * ρ * x by ring]
  refine ⟨hS₁fin, hS₂fin, hvolume β₁ hb₁.le ρ hχ₁, hvolume β₂ hb₂.le (2 * ρ) hχ₂,
    ENNReal.toReal_nonneg, hS₁₂', hS₂D', by linarith only [hk₁'], hk₂', herr₁, herr₂, hlarge, ?_⟩
  intro ℓ hℓ hℓρ
  have hband (y : ℝ) (hy : ℓ < y) (hyρ : y ≤ ρ) :
      ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y ∧
      v₁ * G * x * y ≤ 1 ∧ v₂ * G * x * y ≤ 1 ∧
      ℓ / (8 * Real.exp 1 * ρ) ≤ c₀fun (v₂ * G * x * y) - c₀fun (v₁ * G * x * y) := by
    have hΔ : 1 / (4 * ρ) ≤ v₁ * G * x - v₂ * G * x := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hgap, show (v₁ * G * x - v₂ * G * x) * (4 * ρ) = 4 * ((v₁ * G * x - v₂ * G * x) * ρ) by ring]
    have hΔ' : ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y := by
      rw [← sub_mul, div_eq_inv_mul, ← one_div]
      exact (mul_le_mul_of_nonneg_right hΔ hℓ.le).trans
        (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr (by gcongr)))
    have h₁ : v₁ * G * x * y ≤ 1 := by
      calc
        _ ≤ v₁ * G * x * ρ := mul_le_mul_of_nonneg_left hyρ (mul_nonneg (mul_nonneg (hv₂.trans hv₁₂) hG.le) hx.le)
        _ = k₁ := by dsimp [k₁]; ring
        _ ≤ 1 := hk₁hi
    have h₂₁ : v₂ * G * x * y ≤ v₁ * G * x * y := by gcongr; exact hℓ.le.trans hy.le
    refine ⟨hΔ', h₁, h₂₁.trans h₁, ?_⟩
    exact (show ℓ / (8 * Real.exp 1 * ρ) ≤
      (v₁ * G * x * y - v₂ * G * x * y) / (2 * Real.exp 1) by
        convert div_le_div_of_nonneg_right hΔ' (by positivity : 0 ≤ 2 * Real.exp 1) using 1
        field_simp; norm_num).trans (shellKernel_gap h₂₁ h₁)
  have hH : H (Set.Ioi (ENNReal.ofReal ℓ)) C = shellRow L β C n (shellTail (G * x) ℓ) := by
    simp only [H, n, Y, shellRow, shellSum, shellTail, Set.mem_Ioi, mul_ite, mul_one, mul_zero]
  have htail := shell_tail_bound hgx hℓ hℓρ hv₁₂ hv₂
    (fun y hy => by simpa only [mul_assoc, c₀fun] using hlarge y hy)
    (fun y hy hyρ => by simpa only [mul_assoc, c₀fun] using (hband y hy hyρ).2.2.2) hDfin
  rw [← hH, hD] at htail
  refine ⟨hband, htail, ?_⟩
  have hn : 0 ≤ 8 * Real.exp 1 * (ρ / ℓ) * (S₂ - S₁) + 5 * (D C - S₁) :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hS₁₂'))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (hS₁₂'.trans hS₂D')))
  have hsq := shell_tail_square ((le_div_iff₀ hℓ).mpr (by simpa using hℓρ))
    hS₁₂' (hS₁₂'.trans hS₂D')
  calc
    _ ≤ _ := pow_le_pow_left' htail 2
    _ = _ := (ENNReal.ofReal_pow hn 2).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hsq.trans (by
      change B * _ ≤ _
      rw [mul_add, ← mul_assoc]
      gcongr <;> exact le_max_right _ _))

end Z6

end
