module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
public import Z6.Proofs.NormalizedCycleHierarchyAndCrudeBoundsOnHistoryOfInputsAux3

/-!
# Assembly over the ranks of the normalized cycle hierarchy on a coarse history

The constants of `rank_bounds` are combined over the ranks `2 ≤ r ≤ N + 3`; the threshold `j₀`
keeps `C₀ j ≤ 1`. The hypotheses are clauses of the uniform history block.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2751
noncomputable section

/-- The pointwise hierarchy at all ranks up to `N + 3` with constants chosen before `L`, the
point and `j`. -/
theorem assemble (N : ℕ) (ν : ℝ) (hν : 0 < ν)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ Csrc > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ}, 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      0 < j → j < j₀ →
      c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j → c₀ ≤ flowG L β → flowB L β ≤ M →
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / flowLambda L β| ≤ C₀ * j →
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) →
      lossP L β < ⊤ →
      ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
      1/2 ≤ (β : ℝ) →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val *
              (mergeRate L A D.val / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
        ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / flowG L β)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val *
              (mergeRate L A D.val / ENNReal.ofReal (flowG L β * chiReal L β) *
                (finLift f A + finLift (fun A' => finLift (fun D' =>
                  ENNReal.ofReal (contactLoss L β 1 A' D')) D.val) A))) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
        normalizedCycleSum L x.toNNReal r (markVector [0, i])
      let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
        normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
      let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
      let lam := flowLambda L β
      let θ (r : ℕ) := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
      (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
        |θ r| + |vRate L β| + |uRate L β| ≤ Csrc * j ∧
        (∀ i : Fin r, i ≠ 0 →
          let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
          let e := timeDeriv L (fun x => c₂ x r i) β + ((r : ℝ) - 1) * c₂ β r i -
            split (c₂ β (r + 1) i.succ) (c₂ β (r + 1) i.castSucc)
          let eξ := timeDeriv L (fun x => cξ x r i) β + (r : ℝ) * cξ β r i -
            (split (cξ β (r + 1) i.succ) (cξ β (r + 1) i.castSucc) + 2 * c₂ β r i)
          DifferentiableAt ℝ (fun x => c₂ x r i) (β : ℝ) ∧
          DifferentiableAt ℝ (fun x => cξ x r i) (β : ℝ) ∧
          |c₂ β r i| + |cξ β r i| ≤ Csrc * j ^ (-ν) ∧ |e| + |eξ| ≤ Csrc * j ^ cexp) ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          let marks := markVector (List.ofFn m)
          let split := ∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
            c₃ β (r + 1) (fun z => if m z < l then (m z).castSucc
              else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)
          let lower := if Function.Injective m then 0 else
            normalizedCycleSum L β r (fun i => if 0 < marks i then 1 else 0)
          let e := timeDeriv L (fun x => c₃ x r m) β + r * c₃ β r m - (split + lower)
          DifferentiableAt ℝ (fun x => c₃ x r m) (β : ℝ) ∧
          |c₃ β r m| ≤ Csrc * j ^ (-ν) ∧ |e| ≤ Csrc * j ^ cexp) := by
  let Nset := {n : Fin (N+4) // 2 ≤ n.val}
  have hn_pos (n : Nset) : NeZero n.val.val := ⟨by have := n.property; omega⟩
  have H (n : Nset) := @rank_bounds n.val.val (hn_pos n) n.property ν hν M c₀ C₀ hc₀ hC₀
    Cmom Cpiv Cpair
  choose Js Cs hCs HS using H
  have hcs (n : Nset) : 0 ≤ Cs n := (hCs n).le
  have hsum : 0 ≤ ∑ n, Cs n := Finset.sum_nonneg fun n _ => hcs n
  have hDE (n : Nset) : Cs n ≤ 1 + ∑ n, Cs n :=
    (Finset.single_le_sum (s := Finset.univ) (fun n _ => hcs n) (Finset.mem_univ n)).trans
      (by linarith)
  refine ⟨1 + Finset.univ.sup Js, by omega, 1 + ∑ n, Cs n, by linarith,
    min (1/2) (1 / (2 * C₀)), ⟨lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro L β j hL hb hj hj' hl hl' hG hBM hrate hvar hP hloss hβ hsupp hmom hsq hforce hpiv
  have hj1 : j ≤ 1 := (hj'.trans_le (min_le_left _ _)).le.trans (by norm_num)
  have hcj : C₀ * j ≤ 1 := by
    have h := (hj'.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  intro c₂ c₃ cξ lam θ r _ hr hrN
  let q : Nset := ⟨⟨r, by omega⟩, hr⟩
  have hJq : Js q ≤ 1 + Finset.univ.sup Js :=
    (Finset.le_sup (f := Js) (Finset.mem_univ q)).trans (by omega)
  exact HS q _ (hDE q) hL hb hβ hj hj1 hcj hl hl' hG hBM hrate hvar hP hloss hsupp
    (fun k hk hk' => hmom k hk (hk'.trans hJq)) hsq hforce
    (fun k hk hk' => hpiv k hk (hk'.trans hJq))

end

end Z6.Auxiliary2751
