module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Assembly.AlternatingClusterKernel

/-! # Assembly of the alternating-exposure boundary identity -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

-- The conditional theorem takes the range and intensity as explicit arguments.
private theorem alternatingClusterKernelInput (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A) := by
  exact alternating_cluster_kernel (L := L) hL (β := β) hβ θ

/-- The Sec. 2 alternating kernel is written with the unanchored volume-biased shape law. Translating
the representative of the second shape reindexes the full lattice sum, with its phase canceled by
covariance of `f`. -/
theorem alternating_exposure_boundary_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β := by
  exact alternating_exposure_boundary_identity_of_inputs alternatingClusterKernelInput hL hβ θ f hf hf₂

end Z6
