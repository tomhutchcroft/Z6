module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux2

/-!
# Reduction of the finite-volume identity to a fixed-intensity identity

The box bracket `μ_n(φ)` of the statement has, at every positive intensity, the explicit raw
derivative `dmu` (opening sum of the outer root-cluster average plus the average of the derivative
of the deficit).
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

/-- The statement of `labelled_clock_finite_volume_generator_identity`, reduced to the identity
`dmu = rawDrift` at each positive intensity. -/
theorem hasDerivAt_of_identity
    {L : ℕ} (_hL : 1 ≤ L) (k : EuclideanSpace ℝ (Fin 6))
    (φ : ℕ → ℂ) (_hφ : BddAbove (Set.range fun N => ‖φ N‖)) (n : ℕ) :
    open Classical in
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let box : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
    let cfg : (Bond → Bool) → Bond → Bool := fun ω e =>
      if ∀ u ∈ (e : Bond).1, u ∈ box then ω e else false
    let P (t : ℝ≥0) (S : Set (Bond → Bool)) : ℝ :=
      (percolationMeasure L t {ω | cfg ω ∈ S}).toReal
    let E (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) : ℂ :=
      ∫ ω : Bond → Bool, Φ (cfg ω) ∂percolationMeasure L t
    let τ (t : ℝ≥0) (U : Finset Site) (x y : Site) : ℝ := P t {ω | y ∈ clusterOff U ω x}
    let D (t : ℝ≥0) (U : Finset Site) (x x' y y' : Site) : ℝ :=
      τ t U x x' * τ t U y y' -
        P t {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}
    let g (t : ℝ≥0) (U : Finset Site) (f : Site → ℂ) (b c : Site) : ℂ :=
      ∑ x ∈ box \ U, ∑ y ∈ box \ U,
        (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
          ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (D t U x x' y y' : ℂ)
    let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
      (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
        finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
    let μ (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * g t F phase b c
    let source (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
          (P t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
            attachWeight L A b * attachWeight L A' c *
              (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
            ∑ x' ∈ A, ∑ y' ∈ A', phase (y' - x')
    let attachX (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        ∑ x ∈ box \ F, ∑ y ∈ box \ F,
          (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
            E t fun ω' => finLift (fun A =>
              ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                  (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
                ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
                  ∑ w ∈ C, ∑ y' ∈ box,
                    f (y' - w) * ((τ t F y y' - τ t (F ∪ A) y y' : ℝ) : ℂ))
              (clusterOff F ω' x)
    let domainLoss (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        E t fun ω' =>
          ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
              (C : Set Site) ∈ clustersOff F ω'),
            ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
              (g t F f b c - g t (F ∪ C) f b c)
    let internal (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F,
        (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
          (bondRate L e : ℂ) *
            (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
          g t F f b c
    let rawDrift (t : ℝ≥0) : ℂ :=
      (switchingFactor L t : ℂ) * μ t (clockGeneratorTest φ) + source t φ +
        attachX t phase φ + attachX t (fun z => phase (-z)) φ -
        domainLoss t phase φ + internal t phase φ
    (∀ β : ℝ≥0, 0 < β → dmu L box β phase φ = rawDrift β) →
    ∀ β : ℝ≥0, 0 < β → HasDerivAt (fun b : ℝ => μ b.toNNReal φ) (rawDrift β) (β : ℝ) := by
  intro θ phase box cfg P E τ D g bracket μ source attachX domainLoss internal rawDrift hid β hβ
  have hcfg : ∀ ω, cfg ω = ext box (res box ω) := fun ω => funext fun e => by
    classical
    exact ite_box_eq box ω e
  have hE : ∀ t : ℝ≥0, E t = Ex L box t := by
    intro t
    funext Φ
    show ∫ ω, Φ (cfg ω) ∂percolationMeasure L t = _
    simp_rw [hcfg]
    exact integral_eq_Ex L box t Φ
  have hP : ∀ t : ℝ≥0, P t = PR L box t := by
    intro t
    funext S
    show (percolationMeasure L t {ω | cfg ω ∈ S}).toReal = _
    simp_rw [hcfg]
    exact real_eq_sum L box t S
  have hμ : ∀ t : ℝ≥0, μ t φ = bracketF box (Ex L box t) (labObs L box (PR L box t) phase φ) := by
    intro t
    rw [← hE t, ← hP t]
    rfl
  have hd := hasDerivAt_bracket L box β phase φ
  rw [← hid β hβ]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < β from hβ)] with b hb
  rw [hμ, Real.coe_toNNReal b hb.le]

end Auxiliary2576
end Z6
