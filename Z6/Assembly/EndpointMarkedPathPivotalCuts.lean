module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Proofs.EndpointMarkedPathPivotalCuts
public import Z6.Assembly.SwitchingLemma
public import Z6.Assembly.CycleLongStretchSmallPieceMass
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.PivotalVolumeMomentBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the endpoint-marked path pivotal cuts -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The sentinels in the gap count are 0 and N+1. The endpoint-marked path is normalized by its
non-loop unit.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem endpoint_marked_path_pivotal_cuts (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ j ∈ a, i < j ∧ j - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ γ * zetaReal L β)
        let a := fun j : Fin (n + 1) => if j = 0 ∨ j = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun j => a j + (if j = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < lam ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (C * lam ^ (γ / 8)) ∧
        bullet (fun ω z => if lam ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (C * lam ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ j, normalizedVolume L β (q j) < lam ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (C * lam ^ (γ / 16)) ∧
         ∀ i, path n (fun j => a j + (if j = i then 1 else 0)) small ≤
           ENNReal.ofReal (C * lam ^ (γ / 32))) := by
  exact endpoint_marked_path_pivotal_cuts_of_inputs
    (fun L hL β hβ0 hβ => Z6.switching_lemma hL hβ0 hβ)
    Z6.cycle_long_stretch_small_piece_mass Z6.stopped_normalized_volume_moments
    Z6.pivotal_volume_moment_bound Z6.stopped_scale_window n hn γ hγ hγ₁ P hP δ M c₀ K K' hδ hc₀ hc₁

end Z6
