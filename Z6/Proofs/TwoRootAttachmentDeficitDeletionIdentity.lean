module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
public import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux2

/-!
# Two-root attachment deficit deletion identity

The proof is in `Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The unnormalized identity applies to positive integer orders (the two normalized orders in use are
1 and 2). The second boundary contraction keeps the original weights J_A. -/
theorem two_root_attachment_deficit_deletion_identity_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_deficit_positivity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
        0 ≤ offDeficit L β U k l x y) ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ), 0 ≤ vertexDeficit L β U x x' y y') ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
        Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
        offDeficit L β U 1 1 x y =
          ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
      (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
      (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
      ∑' z, lossPDisp L β z = lossP L β ∧
      Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
      0 ≤ lossQ L β)
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    let Site := Fin 6 → ℤ
    let j := attachWeight L A
    let ell (m : ℕ) (C : Finset Site) :=
      ∑' x : Site, ENNReal.ofReal (j x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let B (C : Finset Site) :=
      ∑' u : Site, ∑' v : Site, j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
    let lhs := fun ω => ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C
    let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
      let c := ((C : Set Site).encard : ℝ≥0∞)
      mergeRate L A C ^ 2 * (c ^ s * finLift (ell p) C + c ^ p * finLift (ell s) C)
      ∂percolationMeasure L β
    let prodLoss := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C * finLift (ell s) C * finLift (ell p) C ∂percolationMeasure L β
    (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
      (mergeRate L A C).toReal * finLift B C)) ∧
    (∀ C : Finset Site,
      (∀ u : Site, Summable (fun v : Site => j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
      Summable (fun u : Site => ∑' v : Site, j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
    Integrable lhs (percolationMeasure L β) ∧ diag < ⊤ ∧ prodLoss < ⊤ ∧
    (∫ ω, lhs ω ∂percolationMeasure L β) = diag.toReal - prodLoss.toReal := by
  intro Site j ell B lhs diag prodLoss
  have hci : Auxiliary270.CondInd L β := fun C x E hE => h_cluster_conditioning_indep L β C x E hE
  have hdef := (h_deficit_positivity L hL β hβ).1
  have hmono : ∀ (C : Auxiliary270.ExteriorSet A) (m : ℕ), 1 ≤ m → ∀ y,
      offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y :=
    fun C m hm y => ((h_exterior_deletion_loss_nonneg L hL β hβ A C.val C.property m hm).1 y).1
  have hB : ∀ C : Finset Site, B C = Auxiliary271.Qf L β A s p A - Auxiliary271.Qf L β A s p (A ∪ C) :=
    fun C => (Auxiliary271.B_facts L β A s p C).1
  have lf := Auxiliary271.lhs_facts hβ hdef A s p hs hp B hB
  have df : diag = Auxiliary271.DgE L β A s p := Auxiliary271.diag_fin hβ A s p
  have pf : prodLoss = Auxiliary271.PlE L β A s p := Auxiliary271.prod_fin hβ A s p
  have fr := Auxiliary271.final_real hβ hci A hmono hdef s p hs hp
  refine ⟨lf.1, fun C => (Auxiliary271.B_facts L β A s p C).2, lf.2.1, ?_, ?_, ?_⟩
  · rw [df]; exact fr.1.lt_top
  · rw [pf]; exact fr.2.1.lt_top
  · rw [df, pf]
    exact lf.2.2.trans fr.2.2

end Z6

end
