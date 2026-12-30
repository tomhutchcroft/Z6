module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Finite decorated-cycle catalogue
The common cutoff and exponent are fixed before the stopping data. The seeded and double-mark
estimates, then the four-mark cap and tail, control the genuine small mass, identifications, and
boundary errors. The alternating and deletion inputs are applied at the positive profile order of
the standing data. The cutoff sandwich gives the two comparisons.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary457

-- The seeded estimate covers all two- and three-mark placements except a repeated pair.
private theorem aux30_early {L k : ℕ} [NeZero k] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (hl' : flowLambda L β ≤ 1) {γ S U J B : ℝ} (hγ : 0 < γ) (htiny : γ ≤ 2e-6)
    (hS : 0 < S) (hU : 0 < U) (hJ : 0 < J) (hB : 0 < B)
    (hbnd : γ ≤ 1 / (2400 * (2 * (k : ℝ)))) :
    let g := ContactGraph.cycle k
    let r : Fin (2*k) := 0
    let x := flowLambda L β
    let c := γ / 1000
    let mass := fun (b : Fin (2*k) → ℕ) =>
      rootBracket L β (fun ω K => ∑' q : cycleTuples (2*k) ω K, cycleWeight L q.val *
        (∏ i, ((q.val i).encard : ℝ≥0∞) ^ b i) *
        (if ∃ i, normalizedVolume L β (q.val i) < x ^ γ then 1 else 0)) /
          ENNReal.ofReal (cycleUnitU L β (2*k) * zetaReal L β ^ (((∑ i, b i : ℕ) : ℤ) - 2))
    (∀ b : Fin (2*k) → ℕ, let d := ∑ j, b j
      (d = 2 ∨ d = 3) → (∃ i j, i ≠ j ∧ 0 < b i ∧ 0 < b j) →
        mass b ≤ ENNReal.ofReal (S * x ^ (γ / (if d = 2 then 16 else 32)))) →
    (∀ i, mass (markVector [i,i]) ≤ ENNReal.ofReal (U * x ^ (γ / 320))) →
    (∀ (b : Fin g.n → ℕ) (root : Fin g.n), (∑ i, b i) = 2 ∨ (∑ i, b i) = 3 →
       identificationError L β g root b γ ≤ J * x ^ (1 / 4000 : ℝ)) →
    (∀ (b : Fin g.n → ℕ), (∀ i, b i ≤ 2) → 2 ≤ ∑ i, b i → (∑ i, b i) ≤ 3 →
      ∀ u : ℝ, 0 < u → u ≤ 1 / (2400 * (2 * (k : ℝ))) →
        boundaryError L β g r b u ≤ B * x ^ (1 / 80 : ℝ)) →
    ∀ b : Fin (2*k) → ℕ, (∀ i, b i ≤ 2) → 2 ≤ ∑ i, b i → (∑ i, b i) ≤ 3 →
      Three L β g r b γ ((S + U + J + B) * x ^ (c+c)) := by
    intro g r x c mass hs hu hj hb b h2 hmin hmax
    let R := S + U + J + B
    change Three L β g r b γ (R * x ^ (c+c))
    have hn : (∑ i, b i) = 2 ∨ (∑ i, b i) = 3 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases seeded_or_double b h2 hmin with hseed | ⟨i, rfl⟩
      · have h := hs b hn hseed
        refine Auxiliary457.weaken hl hl' hS (by unfold R; linarith only [hU,hJ,hB])
          (p := γ / (if (∑ j, b j) = 2 then 16 else 32)) ?_ (small_genuine hβ γ b ?_ h)
        · unfold c
          split <;> linarith only [hγ]
        · positivity
      · have h := hu i
        exact Auxiliary457.weaken hl hl' hU (by unfold R; linarith only [hS,hJ,hB])
          (p := γ / 320) (by unfold c; linarith only [hγ])
          (small_genuine hβ γ _ (by positivity) h)
    · exact Auxiliary457.weaken hl hl' hJ (by unfold R; linarith only [hS,hU,hB])
        (p := 1 / 4000) (by unfold c; linarith only [htiny])
        (hj b r hn)
    · exact Auxiliary457.weaken hl hl' hB (by unfold R; linarith only [hS,hU,hJ])
        (p := 1 / 80) (by unfold c; linarith only [htiny])
        (hb b h2 hmin hmax γ hγ hbnd)

private theorem aux30_complete_errors {L k : ℕ} [NeZero k] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (hl' : flowLambda L β ≤ 1) {γ R W A D : ℝ} (hγ : 0 < γ)
    (hR : 0 < R) (hW : 0 < W) (hA : 0 < A) (hD : 0 < D)
    (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 2) (hlo : 2 ≤ ∑ i, a i) (hhi : (∑ i, a i) ≤ 4) :
    let g := ContactGraph.cycle k
    let r : Fin (2*k) := 0
    let x := flowLambda L β
    let c := γ / 1000
    let Z := normalizedVolume L β
    let C := R + W*W + W + (parts g).card * W + A + D
    (∀ b : Fin (2*k) → ℕ, (∀ i, b i ≤ 2) → 2 ≤ ∑ i, b i → (∑ i, b i) ≤ 3 →
      Three L β g r b γ (R * x ^ (c+c))) →
    exposureIe L β g r a (small L β g a γ) ≤ A * x ^ (γ / 8) →
    deletionError L β g r a γ ≤ D * x ^ (γ / 9) →
    ∀ tail : ℕ → ℝ≥0∞,
      (∀ d, 1 ≤ d → d ≤ 2 → tail d < ⊤ ∧ x⁻¹ * (tail d).toReal ≤ W * x ^ c) →
      (∀ (a : Fin g.n → ℕ) (j : Fin g.n),
            (∑ i, a i) = 3 → (∀ i, a i ≤ 2) → a j < 2 →
          ∀ F : LabelledTest g a,
            (∀ η A ℓ v, F η A ℓ v ≤ 1) →
          let capped : LabelledTest g a := fun η A ℓ v =>
            if Z (A j) ≤ x ^ (-c) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          let large : LabelledTest g a := fun η A ℓ v =>
            if x ^ (-c) < Z (A j) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          exposureG L β g r a capped ≤ x ^ (-c) * exposureG L β g r a F ∧
          exposureJo L β g r a capped ≤ x ^ (-c) * exposureJo L β g r a F ∧
          exposureG L β g r a large ≤ W * x⁻¹ * (tail (a j + 1)).toReal ∧
          exposureJo L β g r a (withCutoff L β g a γ large) ≤ W * x ^ c ∧
          ∀ (πe : Finpartition (g.parityClass false)) (πo : Finpartition (g.parityClass true)),
            partitionIdentifies πe ∨ partitionIdentifies πo →
          let testedIdentification (test : LabelledTest g a) :=
            (exposureSum L β g r
              (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                ∀ i j, A i = A j ↔
                  (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨
                    ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p))
              (fun ω _ _ => ω none) a (withCutoff L β g a γ test)).toReal /
              exposureUnit L β g a
          testedIdentification capped ≤ x ^ (-c) * testedIdentification F ∧
          testedIdentification large ≤ W * x ^ c) →
    Three L β g r a γ (C * x ^ c) ∧
      exposureIe L β g r a (small L β g a γ) ≤ C * x ^ c ∧
      deletionError L β g r a γ ≤ C * x ^ c := by
    intro g r x c Z C hthree halt hdel tail ht hw
    have hc : 0 < c := by unfold c; positivity
    have hx : 0 < x ^ c := Real.rpow_pos_of_pos hl _
    refine ⟨?_, ?_, ?_⟩
    · by_cases hf : (∑ i, a i) = 4
      · obtain ⟨b,j,hbs,hba,hbj,hadd⟩ := remove_mark a ha hf
        have h4 := Auxiliary457.four (g := g) (r := r) (D := R) (c := c) (γ := γ)
          hβ hl hW a hf b j hbs hbj hadd (hthree b hba (by omega) hbs.le) tail ht (hw b j hbs hba hbj)
        exact h4.mono (mul_le_mul_of_nonneg_right
          (by unfold C; exact (le_add_of_nonneg_right hA.le).trans (le_add_of_nonneg_right hD.le)) hx.le)
      · have hRC : R ≤ C := by
          unfold C
          have : 0 ≤ (↑(parts g).card : ℝ) * W := by positivity
          linarith only [this, sq_nonneg W, hW, hA, hD]
        exact (hthree a ha hlo (by omega)).mono (Auxiliary457.weaken hl hl' hR hRC
          (le_add_of_nonneg_right hc.le) le_rfl)
    · have hAC : A ≤ C := by
        unfold C
        have : 0 ≤ (↑(parts g).card : ℝ) * W := by positivity
        linarith only [this, sq_nonneg W, hW, hR, hD]
      apply Auxiliary457.weaken hl hl' hA hAC (p := γ / 8) (by unfold c; linarith only [hγ])
      exact halt
    · exact Auxiliary457.weaken hl hl' hD (by unfold C; exact le_add_of_nonneg_left (by positivity))
        (p := γ / 9) (by unfold c; linarith only [hγ])
        hdel

-- Include 1 so that the same choice works for an empty catalogue.
private theorem aux30_common_tolerance {ι : Type} [Finite ι] {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) : ∃ τ > (0 : ℝ), ∀ i, τ ≤ t i := by
  let inst := Fintype.ofFinite ι
  let s : Finset ℝ := insert 1 (Finset.univ.image t)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  refine ⟨s.min' hs, ?_, fun i => Finset.min'_le s (t i) ?_⟩
  · have hm := Finset.min'_mem s hs
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with heq | ⟨i, hi⟩
    · rw [heq]
      exact one_pos
    · rw [← hi]
      exact ht i
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem aux30_rank_placement {d k : ℕ} (hd : d ≤ 4) (hk : 2700 ≤ 2 * k) :
    4 * d + 1408 ≤ 2 * k := by omega

private theorem aux30_window_threshold {L n Ns Nu Na Nj Nb Nd Nw : ℕ}
    (hL : 1 + n + Ns + Nu + Na + Nj + Nb + Nd + Nw ≤ L) :
    1 ≤ L ∧ n ≤ L ∧ Ns ≤ L ∧ Nu ≤ L ∧ Na ≤ L ∧ Nj ≤ L ∧ Nb ≤ L ∧ Nd ≤ L ∧ Nw ≤ L := by
  omega

/-- The common cutoff needs alternating_cycle_small_volume_mass and
alternating_cycle_all_even_deletion_bound. -/
theorem finite_decorated_cycle_catalogue_bounds_of_inputs_v2
    (h_small_cluster_seeded_cycle_and_path : ∀ (r n : ℕ) (_ : NeZero r) (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let lam := flowLambda L β
        let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          if ∃ i, normalizedVolume L β (q i) < lam ^ γ then 1 else 0
        let bound (d : ℕ) := ENNReal.ofReal (C * lam ^ (γ / (if d = 2 then 16 else 32)))
        (∀ a : Fin r → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycle a small ≤ bound d) ∧
        (∀ a : Fin (n + 1) → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
          rawPath a < ⊤ ∧ path n a small ≤ bound d))
    (h_small_cluster_double_marked_cycle : ∀ (r : ℕ) (_ : NeZero r) (_hr : 6 ≤ r) (_he : Even r) (γ : ℝ) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        ∀ i : Fin r, cycle (markVector [i, i])
          (fun q => if ∃ j, normalizedVolume L β (q j) < flowLambda L β ^ γ then 1 else 0) ≤
          ENNReal.ofReal (C * flowLambda L β ^ (γ / 320)))
    (h_alternating_cycle_small_volume_mass : ∀ (m : ℕ) (_ : NeZero m) (a : Fin (2 * m) → ℕ) (_ha : ∀ i, a i ≤ 2) (_hn : (∑ i, a i) ≤ 4)
    (_hr : 4 * (∑ i, a i) + 1408 ≤ 2 * m) (γ : ℝ) (_hγ : 0 < γ) (_hγ' : γ ≤ 2e-6) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        exposureSum L β graph root
          (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
            clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
            else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
          (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
            else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ ∧
        exposureIe L β graph root a
            (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0) ≤
          C * flowLambda L β ^ (γ / 8))
    (h_genuine_parity_identification_mass : ∀ (m : ℕ) (_ : NeZero m) (γ : ℝ) (_hγ : 0 < γ) (_hγ' : γ ≤ (1 / 2000 : ℝ) / (60 * (2 * m))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let g := ContactGraph.cycle m
        ∀ (a : Fin g.n → ℕ) (root : Fin g.n), (∑ i, a i) = 2 ∨ (∑ i, a i) = 3 →
          identificationError L β g root a γ ≤ C * flowLambda L β ^ (1 / 4000 : ℝ))
    (h_odd_first_long_cycle_boundary_bound : ∀ (k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
        ∀ γ : ℝ, 0 < γ → γ ≤ Γ →
          boundaryError L β g root a γ ≤ C * lam ^ (1 / 80 : ℝ))
    (h_alternating_cycle_all_even_deletion_bound : ∀ (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let cTrace : ℝ := 2e-6
        let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
        γ ≤ γstar →
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        0 ≤ deletionError L β g root a γ ∧
        deletionError L β g root a γ ≤ C * lam ^ (γ / 9))
    (h_decorated_cycle_four_mark_cap_and_tail : ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (heven : Even r) (ν P : ℝ) (hν : 0 < ν) (γ : ℝ) (hγ : 0 < γ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / aβ
        let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
            (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (rootBracket L β fun ω A =>
            ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
              (A.encard : ℝ≥0∞) *
              ∑' v : (B : Set (Fin 6 → ℤ)),
                ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                  ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                    ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
          (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
        let tail (d : ℕ) := twoContact (fun ω A B y y' v =>
            if lam ^ (-ν) < Z A then
              ENNReal.ofReal (poly ω y y' v * Z A ^ (d - 1) * Z B ^ (3 - d))
            else 0)
        (∀ (d : ℕ), 1 ≤ d → d ≤ 2 →
          tail d < ⊤ ∧ lam⁻¹ * (tail d).toReal ≤ C * lam ^ P) ∧
        ∀ (k : ℕ) (hk : r = 2 * k),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          ∀ (a : Fin g.n → ℕ) (j : Fin g.n),
            (∑ i, a i) = 3 → (∀ i, a i ≤ 2) → a j < 2 →
          ∀ F : LabelledTest g a,
            (∀ η A ℓ v, F η A ℓ v ≤ 1) →
          let capped : LabelledTest g a := fun η A ℓ v =>
            if Z (A j) ≤ lam ^ (-ν) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          let large : LabelledTest g a := fun η A ℓ v =>
            if lam ^ (-ν) < Z (A j) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          exposureG L β g root a capped ≤ lam ^ (-ν) * exposureG L β g root a F ∧
          exposureJo L β g root a capped ≤ lam ^ (-ν) * exposureJo L β g root a F ∧
          exposureG L β g root a large ≤ C * lam⁻¹ * (tail (a j + 1)).toReal ∧
          exposureJo L β g root a (withCutoff L β g a γ large) ≤ C * lam ^ P ∧
          ∀ (πe : Finpartition (g.parityClass false)) (πo : Finpartition (g.parityClass true)),
            partitionIdentifies πe ∨ partitionIdentifies πo →
          let testedIdentification (test : LabelledTest g a) :=
            (exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                ∀ i j, A i = A j ↔
                  (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨
                    ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p))
              (fun ω _ _ => ω none) a (withCutoff L β g a γ test)).toReal /
              exposureUnit L β g a
          testedIdentification capped ≤ lam ^ (-ν) * testedIdentification F ∧
          testedIdentification large ≤ C * lam ^ P)
    (h_cutoff_cycle_positive_sandwich : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (_hγ : 0 < γ)
    (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let Ie := exposureIe L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      let G := exposureG L β g root a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G) ∧
      ((g.odd root = false ∨ Inv F) → G ≤ Ie + boundaryError L β g root a γ) ∧
      (exposureIe L β g root a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g root a (cut (fun _ _ _ _ => 1)) = deletionError L β g root a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureG L β g root a (cut joint) ≤
          exposureIe L β g root a (cut joint) + boundaryError L β g root a γ)
    (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c := by
  intro cPath γstar
  have hstar : 0 < γstar := by unfold γstar cPath; positivity
  obtain ⟨γ₀, hγ₀, hγs, hbound⟩ := Auxiliary457.cutoff_range ranks hranks γstar hstar
  refine ⟨γ₀, hγ₀, hγs, ?_⟩
  intro γ hγ hγ'
  have hg := hγ'.trans hγs
  have htiny : γ ≤ 2e-6 := hg.trans (min_le_left ..)
  have h1 : γ ≤ 1 := htiny.trans (by norm_num)
  -- The three-mark bounds have exponent at least 2c and the cap costs c.
  let c := γ / 1000
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro M
  let Marks (k : ℕ) := {a : Fin (2 * k) → ℕ // (∀ i, a i ≤ 2) ∧
    2 ≤ ∑ i, a i ∧ (∑ i, a i) ≤ 4}
  let fM (k : ℕ) : Finite (Marks k) := by
    let f (a : Marks k) (i : Fin (2 * k)) : Fin 3 :=
      ⟨a.val i, Nat.lt_succ_of_le (a.property.1 i)⟩
    exact Finite.of_injective f fun _ _ h => Subtype.ext (funext fun i =>
      congrArg Fin.val (congrFun h i))
  let I := Σ k : ranks, Marks k.val
  -- The alternating input fixes both the rank and the mark placement before the tolerance.
  have per (i : I) :
      ∃ τ₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τ₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T,
        EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform
          CI Cweak τe Re ae rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder
          rowMomentOrder rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst
          rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let g := ContactGraph.cycle i.1.val
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos
            (by have := hranks _ i.1.property; omega)⟩
          let a := i.2.val
          let E := C * flowLambda L β ^ c
          exposureSum L β g root (alt g) (altEff g) a (fun _ _ _ _ => 1) < ⊤ ∧
            Three L β g root a γ E ∧ exposureIe L β g root a (small L β g a γ) ≤ E ∧
            deletionError L β g root a γ ≤ E := by
    rcases i with ⟨⟨k, hk⟩, a, ha, hlo, hhi⟩
    change Fin (2 * k) → ℕ at a
    change (∑ i, a i) ≤ 4 at hhi
    change 2 ≤ ∑ i, a i at hlo
    have hr := hranks k hk
    let _ : NeZero k := ⟨fun hk0 =>
      (by decide : ¬ 2700 ≤ 0) (by simpa only [hk0, mul_zero] using hr)⟩
    have he : Even (2 * k) := even_two_mul k
    obtain ⟨S, hS, Ns, hs⟩ := h_small_cluster_seeded_cycle_and_path (2 * k) 1 inferInstance
      ((by decide : 3 ≤ 2700).trans hr) le_rfl γ hγ h1 δ M c₀ K K' hδ hc₀ hc₀1
    obtain ⟨U, hU, Nu, hu⟩ := h_small_cluster_double_marked_cycle (2 * k) inferInstance
      ((by decide : 6 ≤ 2700).trans hr) he γ hγ h1 δ M c₀ K K' hδ hc₀ hc₀1
    obtain ⟨τA, hτA, halt⟩ := h_alternating_cycle_small_volume_mass k inferInstance a ha hhi
      (aux30_rank_placement hhi hr) γ hγ htiny Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τJ, hτJ, hj⟩ := h_genuine_parity_identification_mass k inferInstance γ hγ
      (hγ'.trans (hbound k hk).1) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τB, hτB, hb⟩ := h_odd_first_long_cycle_boundary_bound k
      ((by decide : 90 ≤ 2700).trans hr) Cb CopAbs
      δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τD, hτD, hd⟩ := h_alternating_cycle_all_even_deletion_bound k hr γ hγ Cb CopAbs
      δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τW, hτW, hw⟩ := h_decorated_cycle_four_mark_cap_and_tail (2 * k) inferInstance
      ((by decide : 2 ≤ 2700).trans hr) he c c hc γ hγ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    let τ₀ := min τA (min τJ (min τB (min τD τW)))
    refine ⟨τ₀, lt_min hτA (lt_min hτJ (lt_min hτB (lt_min hτD hτW))), ?_⟩
    intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst hprofile
    have hτbounds : τe ≤ τA ∧ τe ≤ τJ ∧ τe ≤ τB ∧ τe ≤ τD ∧ τe ≤ τW := by
      simpa only [τ₀, le_min_iff] using hτ
    obtain ⟨hta, htj, htb, htd, htw⟩ := hτbounds
    obtain ⟨A, hA, Na, halt⟩ := halt τe hτe hta Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst hprofile
    obtain ⟨J, hJ, Nj, hj⟩ := hj τe hτe htj Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    obtain ⟨B, hB, Nb, hb⟩ := hb τe hτe htb Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    obtain ⟨D, hD, Nd, hd⟩ := hd τe hτe htd Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst hprofile
    obtain ⟨W, hW, Nw, hw⟩ := hw τe hτe htw Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    let g := ContactGraph.cycle k
    let R := S + U + J + B
    let C := R + W * W + W + (parts g).card * W + A + D
    have hR : 0 < R := add_pos (add_pos (add_pos hS hU) hJ) hB
    have hC : 0 < C := by
      exact add_pos (add_pos (add_pos_of_pos_of_nonneg
        (add_pos (add_pos_of_pos_of_nonneg hR (mul_self_nonneg W)) hW)
        (mul_nonneg (Nat.cast_nonneg _) hW.le)) hA) hD
    refine ⟨C, hC, 1 + ⌈c₀⁻¹⌉₊ + Ns + Nu + Na + Nj + Nb + Nd + Nw, ?_⟩
    intro L hL T H β hβ htime hT
    obtain ⟨hL1, hLc, hLs, hLu, hLa, hLj, hLb, hLd, hLw⟩ := aux30_window_threshold hL
    obtain ⟨hl, hl'⟩ := Auxiliary242.lambda_le_one hL1 hLc H.1 hβ htime hT
    have hthree := aux30_early (k := k) hβ hl hl' hγ htiny hS hU hJ hB
      (hγ'.trans (hbound k hk).2)
      (hs L hLs T H.1 β hβ htime hT).1 (hu L hLu T H.1 β hβ htime hT)
      (hj L hLj T H β hβ htime hT) (hb L hLb T H β hβ htime hT)
    have hal := halt L hLa T H β hβ htime hT
    have h := hw L hLw T H β hβ htime hT
    refine ⟨?_, aux30_complete_errors (k := k) hβ hl hl' hγ hR hW hA hD a ha hlo hhi hthree ?_
      (hd L hLd T H β hβ htime hT hg a ha hlo hhi).2 _ h.1 (h.2 k rfl)⟩
    · rw [alt_eq]
      exact hal.1
    · refine le_trans (le_of_eq (congrArg (exposureIe L β g (0 : Fin (2 * k)) a) ?_)) hal.2
      funext η A ℓ v
      exact small_eq (g := g) L β γ A
  choose τ₀ hτ₀ hper using per
  obtain ⟨τ₀', hτ₀', hτle⟩ := aux30_common_tolerance hτ₀
  refine ⟨τ₀', hτ₀', ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile
  have per' (i : I) := hper i τe hτe (hτ.trans (hτle i)) Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile
  obtain ⟨C, hC, N, hcat⟩ := Auxiliary457.collect per'
  refine ⟨3 * C, mul_pos (by norm_num) hC, max N (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ htime hT lam k hk g root a ha hlo hhi one sm
  let i : I := ⟨⟨k, hk⟩, a, ha, hlo, hhi⟩
  obtain ⟨B, _, hB, n, hn, h⟩ := hcat i
  have hL1 : 1 ≤ L := (le_max_left ..).trans ((le_max_right ..).trans hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_right ..).trans ((le_max_right ..).trans hL)
  have hl := (Auxiliary242.lambda_le_one hL1 hLc H.1 hβ htime hT).1
  have hp : 0 < lam ^ c := Real.rpow_pos_of_pos hl _
  obtain ⟨hfin, hthree, halt, hdel⟩ := h L (hn.trans ((le_max_left ..).trans hL))
    T H β hβ htime hT
  have hE := mul_le_mul_of_nonneg_right hB hp.le
  have hn' : 0 ≤ C * lam ^ c := (mul_pos hC hp).le
  have hs := h_cutoff_cycle_positive_sandwich L hL1 β hβ γ hγ g (.inl ⟨k, rfl⟩) root a
  obtain ⟨hlo', hup⟩ := Auxiliary457.compare hβ (g := g) (r := root) (a := a) ⟨k, rfl⟩ rfl hn'
    hfin (hthree.mono hE) (halt.trans hE) (hdel.trans hE) hs
  rw [mul_assoc]
  have hle : B * lam ^ c ≤ 3 * (C * lam ^ c) :=
    hE.trans (by linarith only [hn'])
  refine ⟨hthree.1.trans hle, halt.trans hle, hthree.2.1.trans hle,
    hthree.2.2.trans hle, hdel.trans hle, hlo', ?_⟩
  intro d p _ hodd _ _ F hF hf b hb
  exact hup d (fun j => ⟨p j, (hodd j).1⟩) (fun j => (finRotate (2 * k)).symm (p j))
    (fun j => p j) (fun j => (finRotate (2 * k)).apply_symm_apply (p j)) (fun _ => rfl)
    F hF hf (fun z => b z.1 z.2) (fun z => hb z.1 z.2)

end Z6
