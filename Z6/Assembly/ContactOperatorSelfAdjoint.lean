module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Assembly.MomentGenerator
import Z6.Foundations.ClusterConditioning

/-! # Self-adjointness of the contact operator -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **`T_k` is self-adjoint, represented by the pair law.** Below `β_c`, for `k = 2πθ` and
`k`-covariant functions `f, g` of clusters (`f(A + x) = e^(ik·x) f(A)`) with `‖f‖₂, ‖g‖₂ < ∞`
(`(f,g) = Ê[conj f g]`): `(f, T_k g) = (T_k f, g)` and `(f, T_k g) = 𝔼_p[conj f(A) g(B)] =
(Gχ²)⁻¹⟨∑_(B ≠ A) a b W(A,B) conj f(A) g(B)⟩`.
The Hilbert space is the space of covariant `f` with `Ê|f|² < ∞` (`T_k` is bounded there since `D₁
≤ 1/G`). -/
theorem contactOperator_self_adjoint {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
    (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (((A.encard : ℝ≥0∞).toReal : ℂ) *
                ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                ((mergeRate L A B).toReal : ℂ)) *
              (conj (f A) * g B)) := by
  exact contactOperator_self_adjoint_of_inputs
    (fun _L hL _β hβ => moment_generator hL hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    hL hβ θ f g hf hg hf2 hg2

end Z6
