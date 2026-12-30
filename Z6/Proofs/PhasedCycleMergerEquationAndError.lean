module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.EntryStanding
import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartA
import Z6.Proofs.PhasedCycleMergerEquationAndErrorAux

/-! # Phased cycle merger equation and error -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

theorem phased_cycle_merger_equation_and_error_of_inputs
    (h_marked_cycle_exact_merger_expansion :
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))))
    (h_cycle_generator_root_residual_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (m : ℕ) (_hm : m = 1 ∨ m = 2) (Cb CopAbs : ℝ) (δ c₀ : ℝ)
        (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let ζ := zetaReal L β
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
        ∀ (i : Fin r), i ≠ 0 →
        ∀ extra : Option (Fin r),
        let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
        let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
              (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
              cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
        let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
        let bracket := fun (B H : Set (Fin 6 → ℤ)) =>
          finLift (fun A => finLift (fun C =>
            |attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m))| +
              contactLoss L β m A C) H) B
        let mass := Fsum (fun A => ENNReal.ofReal
          (bracket (A 0) (otherClustersUnion A 0)))
        let bound := twoContact (fun ω A H y y' v =>
          ENNReal.ofReal (poly ω y y' v * bracket A H *
            (if extra.isSome then Z A + Z H else 1)))
        mass < ⊤ ∧ bound < ⊤ ∧
        mass.toReal / norm ≤ lam⁻¹ * bound.toReal ∧
        lam⁻¹ * bound.toReal ≤ C * lam ^ (κ₀ / 4))
    (h_marked_same_end_pair_forcing_bound : ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
              E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (_hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (i : Fin r) (_hi : i ≠ 0)
        (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
        (_hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
    ∀ k a : Fin r, a ≤ k → k < i →
    let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle :=
      (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
          (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i)
              (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) :=
              if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
              g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun
        (f : (Bond → Bool) → Set Site → Set Site →
          Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) :=
      ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
        ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
        ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
        g ω A H v w x y))
    (h_cycle_generator_chord_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧ c = κ₀ / 16 ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let ζ := zetaReal L β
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
        ∀ (i : Fin r), i ≠ 0 →
        ∀ extra : Option (Fin r),
        let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
        let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
              (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
              cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
        let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
        let Y := fun A H : Set (Fin 6 → ℤ) => mergeRate L A H / ENNReal.ofReal (G * χ)
        let pairY2 := (rootBracket L β fun ω A =>
          ∑' H : {H : clusters ω // (H : Set (Fin 6 → ℤ)) ≠ A},
          (A.encard : ℝ≥0∞) * ((H : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A H * Y A H ^ 2) / ENNReal.ofReal (G * χ ^ 2)
        let moment := twoContact (fun ω A H y y' v =>
          ENNReal.ofReal (poly ω y y' v * (if extra.isSome then Z A + Z H else 1)) * Y A H)
        let α := κ₀ / (16 * (r : ℝ))
        ∀ (j l : Fin r), j ≠ l →
          let chord := Fsum (fun A => mergeRate L (A j) (A l))
          pairY2 < ⊤ ∧ moment < ⊤ ∧ chord < ⊤ ∧
          chord.toReal / (G * χ * norm) ≤ C * lam⁻¹ * moment.toReal ∧
          lam⁻¹ * moment.toReal ≤ C * lam ^ (-(r : ℝ) * α - 1) * pairY2.toReal + C * lam ∧
          chord.toReal / (G * χ * norm) ≤ C * lam ^ c)
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (h_phased_attachment_deletion_loss_bound : ∀
        (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (B U : Finset (Fin 6 → ℤ)) (_hBU : Disjoint B U) (_hB : B.Nonempty),
    let f (k : EuclideanSpace ℝ (Fin 6)) :=
      fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
    let unit := flowG L β * chiReal L β * B.card
    let loss := fun k => (∑' x, f k x) / (unit : ℂ)
    let μ := percolationMeasure L β
    (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
      twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
        μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
    0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
      (unit : ℂ) * loss k = ∑' x, f k x) ∧
    loss 0 = (contactLoss L β 1 B U : ℂ))
    (R : ℕ) :
    ∃ c > (0 : ℝ), c ≤ ((1 / 250 : ℝ) / 8) / 16 ∧
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      (∀ w : Space, ‖w‖ * ξ ≤ 1 →
        0 < phi L β (θ w) ∧
        ∀ v : Space, (v = w ∨ v = -w) →
        ∀ A S : Finset Site, Disjoint A S → A.Nonempty →
          let unit := G * χ * A.card
          let delTerm := fun x : Site =>
            (attachWeight L A x : ℂ) * phasedDeletionIncrement L β A S x v
          let loss := (∑' x, delTerm x) / (unit : ℂ)
          let terms (ω : Bond → Bool) := fun H : clustersOff (S ∪ A) ω =>
            ((mergeRate L A H).toReal : ℂ) * finLift (fourierVolume v) H
          0 < unit ∧ Summable delTerm ∧ ‖loss‖ ≤ contactLoss L β 1 A S ∧
          (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' H, terms ω H) μ ∧
          (∫ ω, ∑' H, terms ω H ∂μ) =
            (G * χ : ℝ) * (rs w * fourierVolume v A +
              (A.card : ℂ) * (markResidual L β (θ v) A - loss))) ∧
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        cycleSum L β r (markVector [0, i]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.succ]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.castSucc]) < ⊤ ∧
        ∀ w : Space, ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c) := by
  obtain ⟨_, _, partA⟩ := phased_cycle_merger_equation_and_error_partA_of_inputs
    (h_phased_attachment_deletion_loss_bound := h_phased_attachment_deletion_loss_bound)
    (_h_marked_cycle_exact_merger_expansion := h_marked_cycle_exact_merger_expansion)
    (h_box_truncation := h_box_truncation)
    (h_subcritical_uniform_integrability := h_subcritical_uniform_integrability)
    (_h_attachment_row_marginal_and_loss_bounds := h_attachment_row_marginal_and_loss_bounds) R
  obtain ⟨c, hc, hcUpper, partB⟩ := aux25_phased_cycle_merger_partB_of_inputs
    (h_cycle_generator_root_residual_bound := h_cycle_generator_root_residual_bound)
    (h_cycle_generator_chord_bound := h_cycle_generator_chord_bound)
    (h_marked_same_end_pair_forcing_bound := h_marked_same_end_pair_forcing_bound)
    (h_joining_pair_moments_and_power_tails := h_joining_pair_moments_and_power_tails)
    (h_two_seeded_cycle_switching := h_two_seeded_cycle_switching) R
  refine ⟨c, hc, hcUpper, ?_⟩
  intro δ c₀ K K' hc₀ hc₀Le hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  obtain ⟨τA, hτA, partA⟩ :=
    partA δ c₀ K K' hc₀ hc₀Le hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  obtain ⟨τB, hτB, partB⟩ :=
    partB δ c₀ K K' hc₀ hc₀Le hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  refine ⟨min τA τB, lt_min hτA hτB, ?_⟩
  intro τe hτe hτeLe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, LA, _, partA⟩ :=
    partA τe hτe (hτeLe.trans (min_le_left _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, LB, hLB, partB⟩ :=
    partB τe hτe (hτeLe.trans (min_le_right _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  refine ⟨C, hC, max LA LB, hLB.trans (le_max_right _ _), ?_⟩
  intro L hL T hEntry β hβ hStart hStop
  exact ⟨partA L ((le_max_left _ _).trans hL) T hEntry β hβ hStart hStop,
    partB L ((le_max_right _ _).trans hL) T hEntry β hβ hStart hStop⟩

end Z6
