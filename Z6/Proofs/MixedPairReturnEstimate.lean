module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables
import Z6.Foundations.Brackets
import Z6.Foundations.Rerooting
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TripleContactPairMoments

/-! # The mixed pair return estimate -/

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary2977.MixedPairReturnEstimate

noncomputable def pairD (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C * F A C) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

noncomputable def lossD (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A

/-- The normalized volume. -/
noncomputable def Zd (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

/-- The second-moment error of the volume marks. -/
noncomputable def rhoD (L : ℕ) (β : ℝ≥0) (b : ℝ) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (∑' x, ENNReal.ofReal (attachWeight L A x) *
    ∫⁻ ω in {ω | ENNReal.ofReal (b * zetaReal L β) < ((clusterOff A ω x).encard : ℝ≥0∞)},
      ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) /
    ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β * A.card)

theorem pairD_mono (L : ℕ) (β : ℝ≥0) {F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ ω (B : Set (Fin 6 → ℤ)), B ∈ clusters ω → B ≠ cluster ω 0 →
      F (cluster ω 0) B ≤ F' (cluster ω 0) B) : pairD L β F ≤ pairD L β F' := by
  unfold pairD rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  gcongr
  exact h ω B.1 B.2.1 B.2.2

theorem pairD_add (L : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairD L β (fun A B => F A B + F' A B) = pairD L β F + pairD L β F' := by
  unfold pairD
  rw [← ENNReal.add_div]
  congr 1
  rw [← Auxiliary45.rootBracket_pair_add hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F' A B)]
  congr 1
  funext ω A
  refine tsum_congr fun B => ?_
  ring

theorem pairD_const_mul (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairD L β (fun A B => c * F A B) = c * pairD L β F := by
  unfold pairD rootBracket
  rw [← mul_div_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun B => ?_
  ring

theorem good_pt (L : ℕ) (β : ℝ≥0) (b : ℝ) (hb1 : 1 ≤ b) (m i j : ℕ) (hm : m = 1 ∨ m = 2)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (c1 : ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
      rhoD L β b A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B +
        (rhoD L β b A).toReal)
    (c2 : ∀ A B : Set (Fin 6 → ℤ), Zd L β A ≤ ENNReal.ofReal b → Zd L β B ≤ ENNReal.ofReal b →
      Zd L β A ^ i * Zd L β B ^ j ≤ ENNReal.ofReal (b ^ 4))
    (A B : Set (Fin 6 → ℤ)) (hA : A.Nonempty) (hdisj : Disjoint A B)
    (hZA : Zd L β A ≤ ENNReal.ofReal b) (hZB : Zd L β B ≤ ENNReal.ofReal b) :
    Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B ≤
      ENNReal.ofReal (2 * b ^ 5) * (f B * lossD L β 1 A B) +
        Zd L β A ^ i * Zd L β B ^ j * f B * finLift (rhoD L β b) A := by
  by_cases hAf : A.Finite
  · by_cases hBf : B.Finite
    · obtain ⟨A', rfl⟩ : ∃ A' : Finset (Fin 6 → ℤ), (A' : Set (Fin 6 → ℤ)) = A :=
        ⟨hAf.toFinset, hAf.coe_toFinset⟩
      obtain ⟨B', rfl⟩ : ∃ B' : Finset (Fin 6 → ℤ), (B' : Set (Fin 6 → ℤ)) = B :=
        ⟨hBf.toFinset, hBf.coe_toFinset⟩
      have hA' : A'.Nonempty := by simpa using hA
      have hd' : Disjoint A' B' := by simpa using hdisj
      obtain ⟨hρ, hl2⟩ := c1 A' B' hA' hd'
      have hQ := c2 _ _ hZA hZB
      have hloss : ∀ m', (m' = 1 ∨ m' = 2) → lossD L β m' A' B' ≤
          ENNReal.ofReal (2 * b) * lossD L β 1 A' B' + rhoD L β b A' := by
        intro m' hm'
        simp only [lossD, finLift_coe]
        rcases hm' with rfl | rfl
        · calc _ = 1 * ENNReal.ofReal (contactLoss L β 1 A' B') := by simp
            _ ≤ ENNReal.ofReal (2 * b) * ENNReal.ofReal (contactLoss L β 1 A' B') := by
                gcongr
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith)
            _ ≤ _ := le_self_add
        · calc ENNReal.ofReal (contactLoss L β 2 A' B') ≤
              ENNReal.ofReal (2 * b * contactLoss L β 1 A' B' + (rhoD L β b A').toReal) :=
                ENNReal.ofReal_le_ofReal hl2
            _ ≤ ENNReal.ofReal (2 * b * contactLoss L β 1 A' B') +
                ENNReal.ofReal ((rhoD L β b A').toReal) := ENNReal.ofReal_add_le
            _ = _ := by
                rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hρ.ne]
      have hl := hloss m hm
      have hfin : finLift (rhoD L β b) (A' : Set (Fin 6 → ℤ)) = rhoD L β b A' := finLift_coe _ _
      rw [hfin]
      set Q := Zd L β (A' : Set (Fin 6 → ℤ)) ^ i * Zd L β (B' : Set (Fin 6 → ℤ)) ^ j with hQdef
      calc Q * f B' * lossD L β m A' B' ≤ Q * f B' *
            (ENNReal.ofReal (2 * b) * lossD L β 1 A' B' + rhoD L β b A') := by gcongr
        _ = ENNReal.ofReal (2 * b) * Q * (f B' * lossD L β 1 A' B') + Q * f B' * rhoD L β b A' := by
            ring
        _ ≤ ENNReal.ofReal (2 * b) * ENNReal.ofReal (b ^ 4) * (f B' * lossD L β 1 A' B') +
              Q * f B' * rhoD L β b A' := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by linarith)]
            congr 3
            ring
    · have : lossD L β m A B = 0 := by simp [lossD, finLift, hBf]
      simp [this]
  · have : lossD L β m A B = 0 := by simp [lossD, finLift, hAf]
    simp [this]

theorem disjoint_cluster {ω : Bond → Bool} {B : Set (Fin 6 → ℤ)} (hB : B ∈ clusters ω)
    (hne : B ≠ cluster ω 0) : Disjoint (cluster ω 0) B := by
  obtain ⟨x, rfl⟩ := hB
  rw [Set.disjoint_left]
  intro y hy hy'
  apply hne
  rw [← cluster_eq_of_mem hy', cluster_eq_of_mem hy]

theorem mixed_const_exp {d : ℝ} (hd : 0 < d) :
    (d ^ (-(1 / 10000) : ℝ)) ^ 5 * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ) = d ^ (1 + 1 / 200 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  congr 1
  push_cast
  ring

end Auxiliary2977.MixedPairReturnEstimate

open Auxiliary2977.MixedPairReturnEstimate in
theorem mixed_pair_return_estimate_of_inputs
    (h_unmarked_mixed_return_gain :
  ∀ (C₀ : ℝ) (_hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
      (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
            finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
          ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
            (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
            (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
            pair (fun A B => f B * lossAC 1 A B) ≤
              ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)))
    (h_mixed_return_volume_mark_truncation :
  ∀ (C₀ : ℝ) (_hC₀ : 0 < C₀) (m i j : ℕ) (_hm : m = 1 ∨ m = 2) (_hij : i + j ≤ 4) (P : ℝ) (_hP : 0 < P)
      (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
            finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let ζ := zetaReal L β
          ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
            (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
            (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
            let b := d ^ (-(1/10000) : ℝ)
            let ρ (A : Finset (Fin 6 → ℤ)) :=
              (∑' x, ENNReal.ofReal (attachWeight L A x) *
                ∫⁻ ω in {ω | ENNReal.ofReal (b * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞)},
                  ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) /
                ENNReal.ofReal (G * χ * ζ * A.card)
            (∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
              ρ A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B + (ρ A).toReal) ∧
            (∀ A B : Set (Fin 6 → ℤ), Z A ≤ ENNReal.ofReal b → Z B ≤ ENNReal.ofReal b →
              Z A ^ i * Z B ^ j ≤ ENNReal.ofReal (b ^ 4)) ∧
            pair (fun A B => Z A ^ i * Z B ^ j * f B * finLift ρ A) ≤ ENNReal.ofReal (C * d ^ P) ∧
            pair (fun A B => if Z A > ENNReal.ofReal b ∨ Z B > ENNReal.ofReal b then
              Z A ^ i * Z B ^ j * f B * lossAC m A B else 0) ≤ ENNReal.ofReal (C * d ^ P))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (m i j : ℕ) (hm : m = 1 ∨ m = 2) (hij : i + j ≤ 4) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => Z A ^ i * Z B ^ j * f B * lossAC m A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 : ℝ)) := by
  obtain ⟨τ₁, hτ₁, h1⟩ := h_unmarked_mixed_return_gain C₀ hC₀ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, h2⟩ := h_mixed_return_volume_mark_truncation C₀ hC₀ m i j hm hij
    (1 + 1 / 200) (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C₁, hC₁, L₁, h1'⟩ := h1 τe hτe (hle.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₂, hC₂, L₂, h2'⟩ := h2 τe hτe (hle.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨2 * C₁ + 2 * C₂, by positivity, max (max L₁ L₂) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hstand β hβ hS hT
  have hist := hstand.1
  have hLa : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hr1 := h1' L hLa T hstand β hβ hS hT
  have hr2 := h2' L hLb T hstand β hβ hS hT
  obtain ⟨hdpos, hdle⟩ := Auxiliary242.lambda_le_one hL1 hLc hist hβ hS hT
  intro G χ d pair lossAC Z f hinv hbd hvb
  have hr1' : pairD L β (fun A B => f B * lossD L β 1 A B) ≤
      ENNReal.ofReal (C₁ * d ^ (1 + 1/200 + 5/10000 : ℝ)) := hr1 f hinv hbd hvb
  obtain ⟨c1', c2', c3', c4'⟩ := hr2 f hinv hbd hvb
  set b : ℝ := d ^ (-(1 / 10000) : ℝ) with hb
  have hb1 : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdpos hdle (by norm_num)
  have c1 : ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
      rhoD L β b A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B +
        (rhoD L β b A).toReal := c1'
  have c2 : ∀ A B : Set (Fin 6 → ℤ), Zd L β A ≤ ENNReal.ofReal b → Zd L β B ≤ ENNReal.ofReal b →
      Zd L β A ^ i * Zd L β B ^ j ≤ ENNReal.ofReal (b ^ 4) := c2'
  have c3 : pairD L β (fun A B => Zd L β A ^ i * Zd L β B ^ j * f B * finLift (rhoD L β b) A) ≤
      ENNReal.ofReal (C₂ * d ^ (1 + 1 / 200 : ℝ)) := c3'
  have c4 : pairD L β (fun A B => if Zd L β A > ENNReal.ofReal b ∨ Zd L β B > ENNReal.ofReal b then
      Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B else 0) ≤
      ENNReal.ofReal (C₂ * d ^ (1 + 1 / 200 : ℝ)) := c4'
  have hdpos' : 0 < d := hdpos
  have hbn : 0 ≤ b := by linarith
  have hgood : ∀ ω (B : Set (Fin 6 → ℤ)), B ∈ clusters ω → B ≠ cluster ω 0 →
      Zd L β (cluster ω 0) ^ i * Zd L β B ^ j * f B * lossD L β m (cluster ω 0) B ≤
      (if Zd L β (cluster ω 0) > ENNReal.ofReal b ∨ Zd L β B > ENNReal.ofReal b then
        Zd L β (cluster ω 0) ^ i * Zd L β B ^ j * f B * lossD L β m (cluster ω 0) B else 0) +
      (ENNReal.ofReal (2 * b ^ 5) * (f B * lossD L β 1 (cluster ω 0) B) +
        Zd L β (cluster ω 0) ^ i * Zd L β B ^ j * f B * finLift (rhoD L β b) (cluster ω 0)) := by
    intro ω B hB hne
    by_cases hc : Zd L β (cluster ω 0) > ENNReal.ofReal b ∨ Zd L β B > ENNReal.ofReal b
    · simp only [hc, ↓reduceIte]; exact le_self_add
    · simp only [hc, ↓reduceIte, zero_add]
      have hc' := not_or.1 hc
      exact Auxiliary2977.MixedPairReturnEstimate.good_pt L β b hb1 m i j hm f c1 c2 _ B ⟨0, mem_cluster_self ω 0⟩
        (disjoint_cluster hB hne) (not_lt.1 hc'.1) (not_lt.1 hc'.2)
  have hx : b ^ 5 * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ) = d ^ (1 + 1 / 200 : ℝ) :=
    mixed_const_exp hdpos'
  have hdp : 0 ≤ d ^ (1 + 1 / 200 : ℝ) := Real.rpow_nonneg hdpos'.le _
  have hde : 0 ≤ d ^ (1 + 1 / 200 + 5 / 10000 : ℝ) := Real.rpow_nonneg hdpos'.le _
  show pairD L β (fun A B => Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B) ≤
    ENNReal.ofReal ((2 * C₁ + 2 * C₂) * d ^ (1 + 1 / 200 : ℝ))
  calc pairD L β (fun A B => Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B)
      ≤ pairD L β (fun A B =>
          (if Zd L β A > ENNReal.ofReal b ∨ Zd L β B > ENNReal.ofReal b then
            Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B else 0) +
          (ENNReal.ofReal (2 * b ^ 5) * (f B * lossD L β 1 A B) +
            Zd L β A ^ i * Zd L β B ^ j * f B * finLift (rhoD L β b) A)) :=
        pairD_mono L β hgood
    _ = pairD L β (fun A B =>
          if Zd L β A > ENNReal.ofReal b ∨ Zd L β B > ENNReal.ofReal b then
            Zd L β A ^ i * Zd L β B ^ j * f B * lossD L β m A B else 0) +
        (ENNReal.ofReal (2 * b ^ 5) * pairD L β (fun A B => f B * lossD L β 1 A B) +
          pairD L β (fun A B =>
            Zd L β A ^ i * Zd L β B ^ j * f B * finLift (rhoD L β b) A)) := by
        rw [pairD_add L hβ, pairD_add L hβ, pairD_const_mul _ _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C₂ * d ^ (1 + 1 / 200 : ℝ)) +
        (ENNReal.ofReal (2 * b ^ 5) * ENNReal.ofReal (C₁ * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) +
          ENNReal.ofReal (C₂ * d ^ (1 + 1 / 200 : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal ((2 * C₁ + 2 * C₂) * d ^ (1 + 1 / 200 : ℝ)) := by
        have key : 2 * b ^ 5 * (C₁ * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) =
            2 * C₁ * d ^ (1 + 1 / 200 : ℝ) := by rw [← hx]; ring
        rw [← ENNReal.ofReal_mul (by positivity), key,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Z6

end
