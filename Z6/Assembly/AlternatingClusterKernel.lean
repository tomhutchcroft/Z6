module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.AlternatingClusterKernel
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm
import Z6.Assembly.PhiBounds

/-! # Assembly of the alternating cluster kernel -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- Anchors act on nonempty finite sets. The weighted inner product is written on representatives of
the anchored law. The change of coordinates is the bijection of anchored shapes with the pointwise
unit phase for the displacement of their actual anchors. -/
theorem alternating_cluster_kernel {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
  exact alternating_cluster_kernel_of_inputs
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    (fun _ _ hβ θ => fourier_mark_norm hβ θ)
    (fun _ hL _ hβ θ => phi_bounds hL hβ θ) hL hβ θ

end Z6
