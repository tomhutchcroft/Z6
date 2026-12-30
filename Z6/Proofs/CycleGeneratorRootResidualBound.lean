module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SpatialMassIdentities
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.UnmarkedFirstPairContactLossBound
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.CycleGeneratorRootResidualBoundAux

/-! # Root residual of the cycle generator -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
theorem cycle_generator_root_residual_bound_of_inputs
    (h_two_seeded_cycle_switching :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
      (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
        (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
      (hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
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
    (h_joining_pair_moments_and_power_tails :
      ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
    (h_first_attachment_pair_contact_error :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let D (m : ℕ) := finLift (attachRate L β m)
            let ell (m : ℕ) (A C : Finset Site) :=
              ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                (offMoment L β A m x - offMoment L β (A ∪ C) m x)
            let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
              ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
            let κ : ℝ := (1 / 250 : ℝ) / 8
            E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
              ENNReal.ofReal (C * lam ^ (1 + κ / 2)))
    (h_second_attachment_pair_contact_error :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let D (m : ℕ) := finLift (attachRate L β m)
            let ell (m : ℕ) (A C : Finset Site) :=
              ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                (offMoment L β A m x - offMoment L β (A ∪ C) m x)
            let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
              ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
            let κ : ℝ := (1 / 250 : ℝ) / 8
            E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
              ENNReal.ofReal (C * lam ^ (1 + 3 * κ / 8)))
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
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (m : ℕ) (hm : m = 1 ∨ m = 2) (Cb CopAbs : ℝ) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        lam⁻¹ * bound.toReal ≤ C * lam ^ (κ₀ / 4) := by
  classical
  refine ⟨(1 / 250 : ℝ) / 8, by norm_num, rfl, ?_⟩
  intro M
  refine ⟨1, by norm_num, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  let κ : ℝ := (1 / 250 : ℝ) / 8
  let α : ℝ := κ / (16 * r)
  have hκ : 0 < κ := by norm_num [κ]
  have hα : 0 < α := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  obtain ⟨C₁, hC₁, L₁, h₁⟩ := h_first_attachment_pair_contact_error δ M c₀ K K' hc₀ hc₀1 hδ
  obtain ⟨C₂, hC₂, L₂, h₂⟩ := h_second_attachment_pair_contact_error δ M c₀ K K' hc₀ hc₀1 hδ
  obtain ⟨Cr, hCr, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hrow⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨_, _, ht⟩ := h_joining_pair_moments_and_power_tails r (by positivity) δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨Ct, hCt, Lt, ht⟩ := ht 2 α 1 1 (by norm_num) hα (by norm_num) (by norm_num) 1
  let C : ℝ := 2 ^ (r - 2) * 2 * (C₁ + C₂ + (2 + Cr) * Ct)
  refine ⟨C, by positivity, max (max 1 ⌈c₀⁻¹⌉₊) (max (max L₁ L₂) (max Lr Lt)), ?_⟩
  intro L hL T H β hβ hs hT
  have hL₁ : 1 ≤ L := by omega
  have hh : EntryHistory L δ M c₀ K K' T := H.1
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβhalf, _⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hh hβ hs hT
  have hβpos : 0 < β := by exact_mod_cast (by linarith : (0 : ℝ) < β)
  have hG := Auxiliary282.flowG_pos_stopped hL₁ hh hβ hs hT
  have hχ := chiReal_pos hβR
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβR)
  obtain ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL₁ (by omega) hh hβ hs hT
  intro lam G χ Z ζ aβ nχ twoContact poly i hi extra a Fsum norm bracket mass bound
  have haβ : 0 < aβ := div_pos (entryJ_pos hL₁) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (by exact_mod_cast hβpos) (entryJ_pos hL₁))))
  have hn : 0 < nχ := div_pos (mul_pos hG hχ) haβ
  have hnorm : 0 < norm := by
    have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    refine mul_pos hu ?_
    split <;> positivity
  have hZ (A : Set (Fin 6 → ℤ)) : 0 ≤ Z A := div_nonneg ENNReal.toReal_nonneg hζ.le
  let V (A H : Set (Fin 6 → ℤ)) := if extra.isSome then Z A + Z H else 1
  have hV (A H : Set (Fin 6 → ℤ)) : 0 ≤ V A H := by
    unfold V
    split
    · exact add_nonneg (hZ A) (hZ H)
    · exact zero_le_one
  have hmass : mass / ENNReal.ofReal norm ≤ (ENNReal.ofReal lam)⁻¹ * bound := by
    let g (_ : Bond → Bool) (A H : Set (Fin 6 → ℤ)) (_ _ : Fin 6 → ℤ) (_ _ : Fin 2 → Fin 6 → ℤ) :=
      ENNReal.ofReal (bracket A H) * ENNReal.ofReal (V A H)
    have hi' : (0 : Fin r) < i := Fin.pos_iff_ne_zero.mpr hi
    have hsw := h_two_seeded_cycle_switching L hL₁ β hβpos hβ r inferInstance hr i hi
      g (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl hi'
    dsimp only at hsw
    simp only [g, Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsw
    have hSource := Auxiliary366.cycle_input_le hζ i extra (fun A H => ENNReal.ofReal (bracket A H))
    let u := ENNReal.ofReal (cycleUnitU L β r)
    let e := ENNReal.ofReal (if extra.isSome then ζ else 1)
    have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    have heq : ENNReal.ofReal norm = u * e := ENNReal.ofReal_mul hu.le
    have hd : mass / ENNReal.ofReal norm = mass / e / u := by
      rw [heq, mul_comm u e]
      simp only [div_eq_mul_inv, ENNReal.mul_inv
        (.inr ENNReal.ofReal_ne_top : e ≠ 0 ∨ u ≠ ⊤)
        (.inr (ENNReal.ofReal_pos.mpr hu).ne' : e ≠ ⊤ ∨ u ≠ 0), mul_assoc]
    rw [hd]
    refine (ENNReal.div_le_div_right hSource _).trans ?_
    rw [hsw]
    rw [show bound = Auxiliary366.contactBracket L β (fun ω A H y y' v =>
        ENNReal.ofReal (poly ω y y' v * bracket A H * V A H)) from rfl,
      Auxiliary366.contact_eq_arrows]
    refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _)
    intro ω A
    refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun w =>
      tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
    have hp (y y' v : Fin 6 → ℤ) : 0 ≤ poly ω y y' v := by
      dsimp [poly]
      positivity
    rw [ENNReal.ofReal_mul' (hV _ _), ENNReal.ofReal_mul (hp _ _ _), ← mul_assoc]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    exact Auxiliary366.count_choose_bound hr i hi ω (y 0) (y 1) w nχ hn
  have hbound : bound ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 4)) := by
    let Y (A H : Set (Fin 6 → ℤ)) := mergeRate L A H / ENNReal.ofReal (G * χ)
    let f (ω : Bond → Bool) (A H : Set (Fin 6 → ℤ)) (x v : Fin 6 → ℤ) :=
      ENNReal.ofReal ((1 + ((pivotalDist ω x v : ℝ) / nχ)) ^ (r - 2) * bracket A H * V A H)
    have hsplit : bound ≤ (2 : ℝ≥0∞) ^ (r - 2) * 2 *
        Auxiliary366.oneContact L β (fun ω A H x v => Y A H * f ω A H x v) := by
      refine Auxiliary366.contact_reduce hG hχ ((2 : ℝ≥0∞) ^ (r - 2)) (by simp)
        (fun ω A H y y' v => ENNReal.ofReal (poly ω y y' v * bracket A H * V A H)) f ?_
      intro ω A H y y' v
      have h := Auxiliary532.ofReal_poly_le (P := bracket A H * V A H)
        (D := ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ))
        (D₁ := (pivotalDist ω y v : ℝ)) (D₂ := (pivotalDist ω y' v : ℝ)) (r - 2) hn.le
        (by push_cast; exact le_rfl) (by positivity) (by positivity) (by positivity)
      simpa only [f, poly, mul_assoc, mul_comm, mul_left_comm] using h
    have hRow := (hrow L (by omega) T hh β hβ hs hT).2.2
    have hMean := Auxiliary366.attachment_mean_bound hβ hG hχ m (fun A hA =>
      (hRow A ∅ m hA (by simp) hm).1)
    have hbr (A H : Set (Fin 6 → ℤ)) (hA : A.Finite) (hH : H.Finite)
        (hAn : A.Nonempty) (hdis : Disjoint A H) :
        ENNReal.ofReal (bracket A H) ≤ ENNReal.ofReal (2 + Cr) * ENNReal.ofReal G⁻¹ := by
      have hne : hA.toFinset.Nonempty := by simpa [← Finset.coe_nonempty, hA.coe_toFinset] using hAn
      have hd : Disjoint hA.toFinset hH.toFinset := by
        simpa [← Finset.disjoint_coe, hA.coe_toFinset, hH.coe_toFinset] using hdis
      obtain ⟨hDa, hLoss, hLoss'⟩ := hRow _ _ m hne hd hm
      have hDa₀ := Auxiliary280.finLift_attach_nonneg hG.le m (hA.toFinset : Set (Fin 6 → ℤ))
      rw [finLift_coe] at hDa₀
      unfold bracket
      rw [← hA.coe_toFinset, ← hH.coe_toFinset, finLift_coe, finLift_coe,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + Cr)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hab := abs_sub_le (attachRate L β m hA.toFinset) 0
        (volumeBiasedReal L β (finLift (attachRate L β m)))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hDa₀, abs_of_nonneg hMean.1] at hab
      calc
        _ ≤ G⁻¹ + G⁻¹ + Cr / G := by linarith [hMean.2]
        _ = _ := by rw [div_eq_mul_inv]; ring
    let B := fun A H => Y A H * ENNReal.ofReal (bracket A H)
    let c := ENNReal.ofReal (lam ^ (-α))
    let gamma := ENNReal.ofReal G⁻¹
    have hcap := Auxiliary366.oneContact_cutoff hβ hζ r hr nχ hn.le bracket extra.isSome c
      (ENNReal.ofReal (2 + Cr)) gamma hbr
    let μ := Auxiliary366.marksLaw L β nχ
    have ht' := (ht L (by omega) T hh β hβ hs hT).2.2.2 (by positivity) μ
      (fun F hF => by
        let Φ (p : Auxiliary366.Marks) := F p.1 p.2.1 p.2.2.1
        have hΦ : Measurable Φ := hF.comp (measurable_fst.prodMk
          (measurable_snd.fst.prodMk measurable_snd.snd.fst))
        refine (Auxiliary366.marks_integral hβ nχ Φ hΦ).trans ?_
        exact Auxiliary366.oneContact_base (fun A H => F
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ((H.encard : ℝ≥0∞) / ENNReal.ofReal ζ) (Y A H)))
      (fun j F hF => by
        let Φ (p : Auxiliary366.Marks) := F (p.2.2.2 j)
        have hΦ : Measurable Φ := hF.comp ((measurable_pi_apply j).comp measurable_snd.snd.snd)
        exact Auxiliary366.marks_integral hβ nχ Φ hΦ)
    have htail : Auxiliary366.oneContact L β (fun ω A H x v => Auxiliary366.tailTest c gamma r
        (Auxiliary366.marks L β nχ ω A H x v)) ≤ ENNReal.ofReal (Ct * lam ^ 2) := by
      apply Auxiliary366.marks_tail hβ
      simpa only [Auxiliary366.markSize, c, gamma, ENNReal.rpow_natCast, ENNReal.rpow_one,
        Real.rpow_neg_one, Real.rpow_two] using ht'
    have hmeans := marked_attachment_means_of_inputs (fun _ hL _ hb => moment_generator hL hb)
      cluster_conditioning_indep (fun _ _ hb => spatial_mass_identities hb) hL₁ hβ
    let loss (A H : Set (Fin 6 → ℤ)) := finLift (fun A' => finLift (fun H' =>
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
        (offMoment L β A' m x - offMoment L β (A' ∪ H') m x)) /
      ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) H) A
    let D (A H : Set (Fin 6 → ℤ)) := Y A H *
      (ENNReal.ofReal |finLift (attachRate L β m) A -
        volumeBiasedReal L β (finLift (attachRate L β m))| + loss A H)
    have hBD : Auxiliary366.oneContact L β (fun _ A H _ _ => B A H) ≤
        Auxiliary366.oneContact L β (fun _ A H _ _ => D A H) := by
      rw [Auxiliary366.oneContact_base, Auxiliary366.oneContact_base]
      unfold rootBracket
      refine ENNReal.div_le_div_right (lintegral_mono (fun ω =>
        ENNReal.div_le_div_right (tsum_le_tsum (fun H => ?_)) _)) _
      have hdis : Disjoint (cluster ω 0) H.val := by
        obtain ⟨x, hx⟩ := H.prop.1
        rw [← hx]
        exact Auxiliary631.cluster_disjoint_of_ne (fun he => H.prop.2 (hx.symm.trans he.symm))
      have h := Auxiliary366.attachment_bracket_le hL₁ hβ hG hχ hζ m hm
        (volumeBiasedReal L β (finLift (attachRate L β m))) (cluster ω 0) H.val
        ⟨0, mem_cluster_self ω 0⟩ hdis (fun A C hA hd => (hRow A C m hA hd hm).2.1)
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
    have hsmall : Auxiliary366.oneContact L β (fun _ A H _ _ => D A H) ≤
        ENNReal.ofReal ((C₁ + C₂) * lam ^ (1 + 3 * κ / 8)) := by
      rw [Auxiliary366.oneContact_base]
      rcases hm with rfl | rfl
      · simp only [D, loss, hmeans.2.2]
        refine (h₁ L (by omega) T hh β hβ hs hT).trans ?_
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁
          (by linarith : 1 + 3 * κ / 8 ≤ 1 + κ / 2)) hC₁.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · simp only [D, loss, hmeans.2.1, ← sub_sub]
        refine (h₂ L (by omega) T hh β hβ hs hT).trans ?_
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hc : c ^ r = ENNReal.ofReal (lam ^ (-(κ / 16))) := by
      change ENNReal.ofReal (lam ^ (-α)) ^ r = _
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (show 0 ≤ lam from hlam.le)]
      congr 2
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      unfold α
      field_simp
    have htotal := hsplit.trans (mul_le_mul' le_rfl (hcap.trans
      (add_le_add (mul_le_mul' le_rfl (hBD.trans hsmall)) (mul_le_mul' le_rfl htail))))
    refine htotal.trans ?_
    rw [hc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam ^ (-(κ / 16))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + Cr), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hpow : (2 : ℝ≥0∞) ^ (r - 2) * 2 = ENNReal.ofReal (2 ^ (r - 2) * 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold C
    rw [mul_assoc (2 ^ (r - 2) * 2 : ℝ) (C₁ + C₂ + (2 + Cr) * Ct)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he₁ : lam ^ (-(κ / 16)) * ((C₁ + C₂) * lam ^ (1 + 3 * κ / 8)) ≤
        (C₁ + C₂) * lam ^ (1 + κ / 4) := by
      rw [mul_left_comm, ← Real.rpow_add (show 0 < lam from hlam)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by linarith)) (by positivity)
    have he₂ : (2 + Cr) * (Ct * lam ^ 2) ≤ (2 + Cr) * Ct * lam ^ (1 + κ / 4) := by
      rw [← mul_assoc, ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num [κ])) (by positivity)
    rw [add_mul (C₁ + C₂) ((2 + Cr) * Ct)]
    exact add_le_add he₁ he₂
  have hbf : bound < ⊤ := hbound.trans_lt ENNReal.ofReal_lt_top
  have hmf : mass < ⊤ := by
    have ht : mass / ENNReal.ofReal norm < ⊤ := hmass.trans_lt
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hlam)) hbf)
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact (lt_irrefl _ ht)
  refine ⟨hmf, hbf, ?_, ?_⟩
  · have ht : (ENNReal.ofReal lam)⁻¹ * bound ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlam).ne') hbf.ne
    have hreal := ENNReal.toReal_mono ht hmass
    simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hnorm.le, ENNReal.toReal_ofReal (show 0 ≤ lam from hlam.le)] using hreal
  · have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hb
    have h := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hlam.le)
    have he : lam⁻¹ * (C * lam ^ (1 + κ / 4)) = C * lam ^ (κ / 4) := by
      rw [Real.rpow_add (show 0 < lam from hlam), Real.rpow_one]
      calc
        _ = (lam⁻¹ * lam) * (C * lam ^ (κ / 4)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (show lam ≠ 0 from hlam.ne'), one_mul]
    exact h.trans_eq he

end Z6
