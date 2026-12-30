module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.LastVisitPairDeletionBoundAux

import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux
public import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4Aux2

/-!
# Early-window mixed return: the volume-mark step with `j`

This file proves the last step of the mixed return bound, the volume marks and the second-moment
loss, on the early window `s₀/32 ≤ t ≤ s₀` with `j` in place of `λ`, from the coarse inputs.

The loss in the statement (normalized by `G · m_m · |A|` with the ENNReal difference of `offMoment`)
is identified with `contactLoss` for `m = 1, 2` (`loss_eq`).
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2620

/-- `offMoment` is antitone in the deleted set. -/
theorem offMoment_anti (L : ℕ) (β : ℝ≥0) {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (k : ℕ)
    (x : Fin 6 → ℤ) : offMoment L β V k x ≤ offMoment L β U k x := by
  unfold offMoment
  refine lintegral_mono fun ω => ?_
  gcongr
  exact Auxiliary227.clusterOff_mono h ω x

/-- The ENNReal loss numerator of the target is the real `contactLossNum`. -/
theorem ell_eq {L : ℕ} (hL1 : 1 ≤ L) (β : ℝ≥0) {m : ℕ} (hm : m ≠ 0)
    (hv : volumeMoment L β m < ⊤) (A D : Finset (Fin 6 → ℤ)) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ D) m x)) =
      ENNReal.ofReal (contactLossNum L β m A D) := by
  have hle : ∀ x, ENNReal.ofReal (attachWeight L A x) * offMoment L β (A ∪ D) m x ≤
      ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x := fun x =>
    mul_le_mul_right (offMoment_anti L β Finset.subset_union_left m x) _
  simp_rw [ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top)]
  have hsum : (∑' x, (ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x -
      ENNReal.ofReal (attachWeight L A x) * offMoment L β (A ∪ D) m x)) +
      ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β (A ∪ D) m x =
      ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x := by
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_congr fun x => tsub_add_cancel_of_le (hle x)
  rw [ENNReal.eq_sub_of_add_eq (Auxiliary415.tsum_ne_top hL1 β A (A ∪ D) hm hv) hsum,
    Auxiliary415.contactLossNum_eq hL1 β A D hm hv]
  have hS'S := tsum_le_tsum hle
  have hS := Auxiliary415.tsum_ne_top hL1 β A A hm hv
  rw [← ENNReal.toReal_sub_of_le hS'S hS,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hS tsub_le_self)]

/-- `m₁ = χ` and `m₂ = χ ζ`. -/
theorem vm_toReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (hm : m = 1 ∨ m = 2) :
    (volumeMoment L β m).toReal = chiReal L β * zetaReal L β ^ (m - 1) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  rcases hm with rfl | rfl
  · rw [volumeMoment_one, chiReal_coe]
    simp
  · rw [volumeMoment_two, show 2 - 1 = 1 from rfl, pow_one, zetaReal, Real.toNNReal_coe]
    field_simp

/-- The loss of the target equals `contactLoss` for `m = 1, 2`. -/
theorem loss_eq {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) {m : ℕ} (hm : m = 1 ∨ m = 2) (A D : Finset (Fin 6 → ℤ)) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ D) m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) =
      ENNReal.ofReal (contactLoss L β m A D) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hm0 : m ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  rw [ell_eq hL1 β hm0 (volumeMoment_lt_top hβ m), contactLoss, vm_toReal hβ hm]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [contactLossNum, attachWeight]
  · have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
    have hden : 0 < flowG L β * (chiReal L β * zetaReal L β ^ (m - 1)) * A.card := by
      positivity
    rw [← ENNReal.ofReal_div_of_pos hden]
    congr 2
    ring

/-- The direct bound `L_m(A, D) ≤ G⁻¹` (`ℓ_m ≤ |A| m_m`). -/
theorem lossT_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) {m : ℕ} (hm : m = 1 ∨ m = 2) (A D : Finset (Fin 6 → ℤ)) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ D) m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) ≤
      ENNReal.ofReal (1 / flowG L β) := by
  have hm0 : m ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  have hv := volumeMoment_lt_top hβ m
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x :=
        tsum_le_tsum fun x => mul_le_mul_right tsub_le_self _
    _ ≤ A.card * volumeMoment L β m := Auxiliary415.tsum_weight_off_le hL1 β A A hm0
    _ = ENNReal.ofReal ((volumeMoment L β m).toReal * A.card) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv.ne,
          ENNReal.ofReal_natCast, mul_comm]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

theorem hD_of {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (K : Set (Fin 6 → ℤ)) :
    ENNReal.ofReal (finLift (attachRate L β 1) K) ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
  unfold finLift
  split_ifs with hK
  · refine ENNReal.ofReal_le_ofReal ?_
    rcases hK.toFinset.eq_empty_or_nonempty with he | hne
    · rw [he]
      simp [attachRate]
      positivity
    · exact (first_second_attach_rate_bounds_of_inputs
        (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL1 hβ _ hne).1
  · simp

/-- The volume tail budget with `G ≥ c` (constant). -/
theorem budget_const (d G c P : ℝ) (Q : ℕ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c)
    (hG : c ≤ G) (hQ : 10000 * (P + 1) ≤ Q) :
    ((d ^ (-(1 / 10000) : ℝ))⁻¹) ^ Q * (G⁻¹) ^ 3 ≤ c⁻¹ ^ 3 * d ^ P := by
  refine Auxiliary415.budget d G c P Q hd0 hd1 hc ?_ hQ
  calc c * d ^ (0.287 : ℝ) ≤ c * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one hd0.le hd1 (by norm_num)) hc.le
    _ = c := mul_one c
    _ ≤ G := hG

theorem entryJ_le_one {L : ℕ} (hL : 1 ≤ L) : entryJ L ≤ 1 := by
  unfold entryJ
  have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  exact inv_le_one_of_one_le₀ this

noncomputable def pairD (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  Auxiliary415.pairNum L β F / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

noncomputable def lossD (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A

noncomputable def Zd (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

noncomputable def rhoD (L : ℕ) (β : ℝ≥0) (b : ℝ) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  Auxiliary415.tailNum L β A (ENNReal.ofReal (b * zetaReal L β)) /
    ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β * A.card)

theorem lossT_eq {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) {m : ℕ} (hm : m = 1 ∨ m = 2) (A D : Set (Fin 6 → ℤ)) :
    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun D' : Finset (Fin 6 → ℤ) =>
      (∑' x, ENNReal.ofReal (attachWeight L A' x) *
        (offMoment L β A' m x - offMoment L β (A' ∪ D') m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) D) A =
      lossD L β m A D := by
  unfold lossD
  congr 1
  funext A'
  congr 1
  funext D'
  exact loss_eq hL1 hβ hG hm A' D'

theorem lossD_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) {m : ℕ} (hm : m = 1 ∨ m = 2) (A D : Set (Fin 6 → ℤ)) :
    lossD L β m A D ≤ ENNReal.ofReal (1 / flowG L β) := by
  unfold lossD finLift
  split_ifs with hA hD
  · show ENNReal.ofReal (contactLoss L β m hA.toFinset hD.toFinset) ≤ _
    rw [← loss_eq hL1 hβ hG hm]
    exact lossT_le hL1 hβ hG hm _ _
  · exact zero_le
  · exact zero_le

theorem pairD_mono (L : ℕ) (β : ℝ≥0) {F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ ω (B : Set (Fin 6 → ℤ)), B ∈ clusters ω → B ≠ cluster ω 0 →
      F (cluster ω 0) B ≤ F' (cluster ω 0) B) : pairD L β F ≤ pairD L β F' :=
  ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on h) _

theorem pairD_add (L : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairD L β (fun A B => F A B + F' A B) = pairD L β F + pairD L β F' := by
  unfold pairD
  rw [Auxiliary415.pairNum_add hβ, ENNReal.add_div]

theorem pairD_const_mul (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairD L β (fun A B => c * F A B) = c * pairD L β F := by
  unfold pairD
  rw [Auxiliary415.pairNum_const_mul hc, mul_div_assoc]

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

theorem mixed_const_exp {d : ℝ} (hd : 0 < d) :
    (d ^ (-(1 / 10000) : ℝ)) ^ 5 * d ^ (1 + 1 / 200 + 5 / 10000 : ℝ) = d ^ (1 + 1 / 200 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  congr 1
  push_cast
  ring

end Auxiliary2620

/-- entry:analytic
The coarse inputs are used with `Klook := 0`, `A := 1`, `order := 40110`: they give `G ≥ c` and the
volume moments up to order 40110. The second hypothesis is the unmarked gain with `j`. -/
theorem Auxiliary2620.early_mixed_return_of_unmarked_gain
    (h_entry_coarse_inputs_for_early_analytic_estimates :
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
        ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
        ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntrySigmaFourthMoment Cσ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let H := Real.log (1 / entryJ L)
            ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
              |flowTime L β - flowTime L γ| ≤ Klook * H →
              let r := chiReal L γ / chiReal L β
              0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
              c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
              |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
              |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let H := Real.log (1 / j)
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          Cb * entryR L ≤ flowTime L β - Klook * H ∧
          c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β| + |vRate L β| + |uRate L β| +
            |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ order →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
              ENNReal.ofReal (Cmom k)) ∧
          j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
          ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
            let r := chiReal L γ / χ
            let scale := (1 - r) / (G * r * χ)
            0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_unmarked_gain_j : ∀ (C₀ : ℝ), 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let G := flowG L β
          let χ := chiReal L β
          let d := entryJ L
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
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) := by
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, L₂, hL₂1, hL₂⟩ := hco 0 1 40110 le_rfl one_pos
  obtain ⟨C₁, hC₁, L₁, h1⟩ := h_unmarked_gain_j C₀ hC₀
  set Q : ℕ := 20050 with hQdef
  have hQ : 10000 * ((1 + 1 / 200 : ℝ) + 1) ≤ (Q : ℝ) := by rw [hQdef]; norm_num
  set Cz : ℝ := 1 + ∑ k ∈ Finset.range 40111, |Cmom k| with hCzdef
  have hCz : 0 < Cz := by positivity
  have hCmom : ∀ k, k ≤ 40110 → Cmom k ≤ Cz := by
    intro k hk
    have h1 : |Cmom k| ≤ ∑ k ∈ Finset.range 40111, |Cmom k| :=
      Finset.single_le_sum (f := fun k => |Cmom k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 := le_abs_self (Cmom k)
    linarith
  set C₂ : ℝ := 2 * C₀ * Cz ^ 2 * c⁻¹ ^ 3 + 4 * C₀ * Cz * c⁻¹ ^ 3 with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨2 * C₁ + 2 * C₂, by positivity, max (max L₁ L₂) 1, le_max_right _ _, ?_⟩
  intro L hL β hβ hs1 hs2
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  obtain ⟨-, -, -, -, -, hlast⟩ := hL₂ L hLb
  obtain ⟨-, hcG, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmom, -⟩ := hlast β hβ hs1 hs2
  have hr1 := h1 L hLa β hβ hs1 hs2
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < flowG L β := hc.trans_le hcG
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hd0 : 0 < entryJ L := entryJ_pos hL1
  have hd1 : entryJ L ≤ 1 := Auxiliary2620.entryJ_le_one hL1
  have hvbZ : ∀ k : ℕ, k + 1 ≤ 40110 →
      volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) ≤
        ENNReal.ofReal Cz := by
    intro k hk
    rw [Auxiliary253.volumeBiased_Z_eq hβ k, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk' := (hmom (k + 1) (by omega) hk).2.1
    simp only [Nat.add_sub_cancel] at hk'
    exact hk'.trans (hCmom _ (by omega))
  have hD := Auxiliary2620.hD_of hL1 hβ hG
  have hv1 := volumeMoment_lt_top hβ 1
  have hv2 := volumeMoment_lt_top hβ 2
  intro Site G χ ζ j₀ E Z ell loss i l hil m hm f hinv hbd hvb
  set b : ℝ := entryJ L ^ (-(1 / 10000) : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hd0 _
  have hb1 : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  -- the unmarked gain
  have hr1' : Auxiliary2620.pairD L β (fun A B => f B * Auxiliary2620.lossD L β 1 A B) ≤
      ENNReal.ofReal (C₁ * entryJ L ^ (1 + 1/200 + 5/10000 : ℝ)) := hr1 f hinv hbd hvb
  -- ρ
  have hZc : (volumeMoment L β (Q + 2)).toReal / (chiReal L β * zetaReal L β ^ (Q + 1)) ≤ Cz := by
    have hk' := (hmom (Q + 2) (by omega) (by omega)).2.1
    exact hk'.trans (hCmom _ (by omega))
  have hden : 0 < chiReal L β * zetaReal L β ^ (Q + 1) := by positivity
  have hV : volumeMoment L β (Q + 2) = ENNReal.ofReal
      ((volumeMoment L β (Q + 2)).toReal / (chiReal L β * zetaReal L β ^ (Q + 1)) *
        (chiReal L β * zetaReal L β ^ (Q + 1))) := by
    rw [div_mul_cancel₀ _ hden.ne', ENNReal.ofReal_toReal (volumeMoment_lt_top hβ _).ne]
  have hbinv : 0 ≤ (b⁻¹) ^ Q := by positivity
  have hρall : ∀ A : Finset (Fin 6 → ℤ),
      Auxiliary2620.rhoD L β b A ≤ ENNReal.ofReal (Cz * (b⁻¹) ^ Q / flowG L β) := by
    intro A
    refine (Auxiliary415.rho_le hL1 β A hb0 Q hG hχ hζ hV).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right
      (by rw [mul_comm _ ((b⁻¹) ^ Q), mul_comm Cz]; exact mul_le_mul_of_nonneg_left hZc hbinv)
      hG.le
  have hbud := Auxiliary2620.budget_const (entryJ L) (flowG L β) c (1 + 1 / 200) Q hd0 hd1 hc hcG hQ
  have c1 : ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
      Auxiliary2620.rhoD L β b A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B +
        (Auxiliary2620.rhoD L β b A).toReal := by
    intro A B hA hAB
    exact ⟨lt_of_le_of_lt (hρall A) ENNReal.ofReal_lt_top,
      Auxiliary415.loss_ineq hL1 hβ hv1 hv2 hb0.le A B hA⟩
  have c2 : ∀ A B : Set (Fin 6 → ℤ), Auxiliary2620.Zd L β A ≤ ENNReal.ofReal b →
      Auxiliary2620.Zd L β B ≤ ENNReal.ofReal b →
      Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l ≤ ENNReal.ofReal (b ^ 4) := by
    intro A B hA hB
    calc Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l
        ≤ ENNReal.ofReal b ^ i * ENNReal.ofReal b ^ l := by gcongr
      _ = ENNReal.ofReal (b ^ (i + l)) := by
        rw [pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hb0.le,
          ENNReal.ofReal_pow hb0.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 hil)
  have c3 : Auxiliary2620.pairD L β (fun A B => Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B *
      finLift (Auxiliary2620.rhoD L β b) A) ≤ ENNReal.ofReal (C₂ * entryJ L ^ (1 + 1 / 200 : ℝ)) := by
    set ρm := ENNReal.ofReal (Cz * (b⁻¹) ^ Q / flowG L β) with hρm
    set c3 := ρm * ENNReal.ofReal (C₀ / flowG L β) with hc3
    have hpt : ∀ A C : Set (Fin 6 → ℤ), Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β C ^ l * f C *
        finLift (Auxiliary2620.rhoD L β b) A ≤
        c3 * (Auxiliary2620.Zd L β A ^ (2 * i) + Auxiliary2620.Zd L β C ^ (2 * l)) := by
      intro A C
      have hfl : finLift (Auxiliary2620.rhoD L β b) A ≤ ρm := by
        unfold finLift
        split_ifs with hA
        · exact hρall _
        · exact zero_le
      have h1 : Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β C ^ l ≤
          Auxiliary2620.Zd L β A ^ (2 * i) + Auxiliary2620.Zd L β C ^ (2 * l) := by
        have := Auxiliary415.mul_le_sq_add_sq (Auxiliary2620.Zd L β A ^ i) (Auxiliary2620.Zd L β C ^ l)
        rwa [← pow_mul, ← pow_mul, mul_comm i 2, mul_comm l 2] at this
      calc _ ≤ (Auxiliary2620.Zd L β A ^ (2 * i) + Auxiliary2620.Zd L β C ^ (2 * l)) *
            ENNReal.ofReal (C₀ / flowG L β) * ρm :=
            mul_le_mul' (mul_le_mul' h1 (hbd C)) hfl
        _ = _ := by rw [hc3]; ring
    have hc3top : c3 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    unfold Auxiliary2620.pairD
    refine (ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on
      (F' := fun A C => c3 * (Auxiliary2620.Zd L β A ^ (2 * i) + Auxiliary2620.Zd L β C ^ (2 * l)))
      fun ω C _ _ => hpt _ _) _).trans ?_
    refine (Auxiliary415.pair_sum_le hL1 hβ hD (fun A => Auxiliary2620.Zd L β A ^ (2 * i))
      (fun C => Auxiliary2620.Zd L β C ^ (2 * l))
      (fun z K => Auxiliary415.Z_shift_inv _ _ z K) hc3top (hvbZ _ (by omega))
      (hvbZ _ (by omega))).trans ?_
    rw [hc3, hρm, Auxiliary415.ofReal_prod3 (by positivity) (by positivity) (by positivity) hCz.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Cz * (b⁻¹) ^ Q / flowG L β * (C₀ / flowG L β) *
        ((flowG L β)⁻¹ * (Cz + Cz)) = 2 * C₀ * Cz ^ 2 * ((b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3) := by
      field_simp
      ring
    have hbud' : (b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3 ≤ c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ) :=
      hbud
    have hdP : 0 ≤ entryJ L ^ (1 + 1 / 200 : ℝ) := Real.rpow_nonneg hd0.le _
    rw [e]
    calc _ ≤ 2 * C₀ * Cz ^ 2 * (c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbud' (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 4 * C₀ * Cz * c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ) := by positivity
          rw [hC₂def]
          nlinarith
  have c4 : Auxiliary2620.pairD L β (fun A B =>
      if Auxiliary2620.Zd L β A > ENNReal.ofReal b ∨ Auxiliary2620.Zd L β B > ENNReal.ofReal b then
        Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B * Auxiliary2620.lossD L β m A B else 0) ≤
      ENNReal.ofReal (C₂ * entryJ L ^ (1 + 1 / 200 : ℝ)) := by
    set c4 := ENNReal.ofReal ((b⁻¹) ^ Q) * ENNReal.ofReal (C₀ / flowG L β) *
      ENNReal.ofReal (1 / flowG L β) with hc4
    have hpt : ∀ ω : Bond → Bool, ∀ C ∈ clusters ω, C ≠ cluster ω 0 →
        (if Auxiliary2620.Zd L β (cluster ω 0) > ENNReal.ofReal b ∨ Auxiliary2620.Zd L β C > ENNReal.ofReal b then
          Auxiliary2620.Zd L β (cluster ω 0) ^ i * Auxiliary2620.Zd L β C ^ l * f C *
            Auxiliary2620.lossD L β m (cluster ω 0) C else 0) ≤
        c4 * (((Auxiliary2620.Zd L β (cluster ω 0)) ^ (2 * (i + Q)) +
            (Auxiliary2620.Zd L β (cluster ω 0)) ^ (2 * i)) +
          ((Auxiliary2620.Zd L β C) ^ (2 * l) + (Auxiliary2620.Zd L β C) ^ (2 * (l + Q)))) := by
      intro ω C hC hne
      split_ifs with hcond
      · have hloss : Auxiliary2620.lossD L β m (cluster ω 0) C ≤ ENNReal.ofReal (1 / flowG L β) :=
          Auxiliary2620.lossD_le hL1 hβ hG hm _ _
        have hmk := Auxiliary415.markov_pt (Auxiliary2620.Zd L β (cluster ω 0)) (Auxiliary2620.Zd L β C) i l Q hb0 hcond
        calc _ ≤ (ENNReal.ofReal ((b⁻¹) ^ Q) *
              (((Auxiliary2620.Zd L β (cluster ω 0)) ^ (2 * (i + Q)) +
                (Auxiliary2620.Zd L β (cluster ω 0)) ^ (2 * i)) +
                ((Auxiliary2620.Zd L β C) ^ (2 * l) + (Auxiliary2620.Zd L β C) ^ (2 * (l + Q))))) *
              ENNReal.ofReal (C₀ / flowG L β) * ENNReal.ofReal (1 / flowG L β) :=
              mul_le_mul' (mul_le_mul' hmk (hbd C)) hloss
          _ = _ := by rw [hc4]; ring
      · exact zero_le
    have hc4top : c4 ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hvsum : ∀ a k : ℕ, a + 1 ≤ 40110 → k + 1 ≤ 40110 →
        volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ a +
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) ≤
        ENNReal.ofReal Cz + ENNReal.ofReal Cz := by
      intro a k ha hk
      rw [Auxiliary415.volumeBiased_add hβ]
      exact add_le_add (hvbZ a ha) (hvbZ k hk)
    unfold Auxiliary2620.pairD
    refine (ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on
      (F' := fun A C => c4 * (((Auxiliary2620.Zd L β A) ^ (2 * (i + Q)) + (Auxiliary2620.Zd L β A) ^ (2 * i)) +
          ((Auxiliary2620.Zd L β C) ^ (2 * l) + (Auxiliary2620.Zd L β C) ^ (2 * (l + Q))))) hpt) _).trans ?_
    refine (Auxiliary415.pair_sum_le hL1 hβ hD
      (fun A => (Auxiliary2620.Zd L β A) ^ (2 * (i + Q)) + (Auxiliary2620.Zd L β A) ^ (2 * i))
      (fun C => (Auxiliary2620.Zd L β C) ^ (2 * l) + (Auxiliary2620.Zd L β C) ^ (2 * (l + Q)))
      (fun z K => congrArg₂ (· + ·) (Auxiliary415.Z_shift_inv (zetaReal L β) _ z K)
        (Auxiliary415.Z_shift_inv (zetaReal L β) _ z K)) hc4top
      (hvsum _ _ (by omega) (by omega)) (hvsum _ _ (by omega) (by omega))).trans ?_
    rw [hc4, Auxiliary415.ofReal_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
      hCz.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (b⁻¹) ^ Q * (C₀ / flowG L β) * (1 / flowG L β) *
        ((flowG L β)⁻¹ * ((Cz + Cz) + (Cz + Cz))) =
        4 * C₀ * Cz * ((b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3) := by
      field_simp
      ring
    have hbud' : (b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3 ≤ c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ) :=
      hbud
    have hdP : 0 ≤ entryJ L ^ (1 + 1 / 200 : ℝ) := Real.rpow_nonneg hd0.le _
    rw [e]
    calc _ ≤ 4 * C₀ * Cz * (c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbud' (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 2 * C₀ * Cz ^ 2 * c⁻¹ ^ 3 * entryJ L ^ (1 + 1 / 200 : ℝ) := by positivity
          rw [hC₂def]
          nlinarith
  -- combination (as in `mixed_pair_return_estimate_of_inputs`)
  have hgood : ∀ ω (B : Set (Fin 6 → ℤ)), B ∈ clusters ω → B ≠ cluster ω 0 →
      Auxiliary2620.Zd L β (cluster ω 0) ^ i * Auxiliary2620.Zd L β B ^ l * f B *
        Auxiliary2620.lossD L β m (cluster ω 0) B ≤
      (if Auxiliary2620.Zd L β (cluster ω 0) > ENNReal.ofReal b ∨ Auxiliary2620.Zd L β B > ENNReal.ofReal b then
        Auxiliary2620.Zd L β (cluster ω 0) ^ i * Auxiliary2620.Zd L β B ^ l * f B *
          Auxiliary2620.lossD L β m (cluster ω 0) B else 0) +
      (ENNReal.ofReal (2 * b ^ 5) * (f B * Auxiliary2620.lossD L β 1 (cluster ω 0) B) +
        Auxiliary2620.Zd L β (cluster ω 0) ^ i * Auxiliary2620.Zd L β B ^ l * f B *
          finLift (Auxiliary2620.rhoD L β b) (cluster ω 0)) := by
    intro ω B hB hne
    by_cases hcnd : Auxiliary2620.Zd L β (cluster ω 0) > ENNReal.ofReal b ∨
        Auxiliary2620.Zd L β B > ENNReal.ofReal b
    · simp only [hcnd, ↓reduceIte]; exact le_self_add
    · simp only [hcnd, ↓reduceIte, zero_add]
      have hc' := not_or.1 hcnd
      exact Auxiliary2620.good_pt L β b hb1 m i l hm f c1 c2 _ B ⟨0, mem_cluster_self ω 0⟩
        (Auxiliary415.disjoint_of_clusters hB hne) (not_lt.1 hc'.1) (not_lt.1 hc'.2)
  have hx : b ^ 5 * entryJ L ^ (1 + 1 / 200 + 5 / 10000 : ℝ) = entryJ L ^ (1 + 1 / 200 : ℝ) :=
    Auxiliary2620.mixed_const_exp hd0
  have hdp : 0 ≤ entryJ L ^ (1 + 1 / 200 : ℝ) := Real.rpow_nonneg hd0.le _
  have hde : 0 ≤ entryJ L ^ (1 + 1 / 200 + 5 / 10000 : ℝ) := Real.rpow_nonneg hd0.le _
  have hlossfun : (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) =
      (fun A D => Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β D ^ l * f D * Auxiliary2620.lossD L β m A D) := by
    funext A D
    exact congrArg _ (Auxiliary2620.lossT_eq hL1 hβ hG hm A D)
  show Auxiliary2620.pairD L β (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
    ENNReal.ofReal ((2 * C₁ + 2 * C₂) * entryJ L ^ (1 + 1 / 200 : ℝ))
  rw [hlossfun]
  calc Auxiliary2620.pairD L β (fun A B => Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B *
        Auxiliary2620.lossD L β m A B)
      ≤ Auxiliary2620.pairD L β (fun A B =>
          (if Auxiliary2620.Zd L β A > ENNReal.ofReal b ∨ Auxiliary2620.Zd L β B > ENNReal.ofReal b then
            Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B * Auxiliary2620.lossD L β m A B else 0) +
          (ENNReal.ofReal (2 * b ^ 5) * (f B * Auxiliary2620.lossD L β 1 A B) +
            Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B * finLift (Auxiliary2620.rhoD L β b) A)) :=
        Auxiliary2620.pairD_mono L β hgood
    _ = Auxiliary2620.pairD L β (fun A B =>
          if Auxiliary2620.Zd L β A > ENNReal.ofReal b ∨ Auxiliary2620.Zd L β B > ENNReal.ofReal b then
            Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B * Auxiliary2620.lossD L β m A B else 0) +
        (ENNReal.ofReal (2 * b ^ 5) * Auxiliary2620.pairD L β (fun A B => f B * Auxiliary2620.lossD L β 1 A B) +
          Auxiliary2620.pairD L β (fun A B =>
            Auxiliary2620.Zd L β A ^ i * Auxiliary2620.Zd L β B ^ l * f B * finLift (Auxiliary2620.rhoD L β b) A)) := by
        rw [Auxiliary2620.pairD_add L hβ, Auxiliary2620.pairD_add L hβ,
          Auxiliary2620.pairD_const_mul _ _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C₂ * entryJ L ^ (1 + 1 / 200 : ℝ)) +
        (ENNReal.ofReal (2 * b ^ 5) *
          ENNReal.ofReal (C₁ * entryJ L ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) +
          ENNReal.ofReal (C₂ * entryJ L ^ (1 + 1 / 200 : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal ((2 * C₁ + 2 * C₂) * entryJ L ^ (1 + 1 / 200 : ℝ)) := by
        have key : 2 * b ^ 5 * (C₁ * entryJ L ^ (1 + 1 / 200 + 5 / 10000 : ℝ)) =
            2 * C₁ * entryJ L ^ (1 + 1 / 200 : ℝ) := by rw [← hx]; ring
        rw [← ENNReal.ofReal_mul (by positivity), key,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

set_option linter.unusedVariables false in
/-- arm-pair rows of the early incoming mixture. -/
theorem Auxiliary2620.early_mixed_return_of_rows
    (h_entry_coarse_inputs_for_early_analytic_estimates :
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
        ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
        ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntrySigmaFourthMoment Cσ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let H := Real.log (1 / entryJ L)
            ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
              |flowTime L β - flowTime L γ| ≤ Klook * H →
              let r := chiReal L γ / chiReal L β
              0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
              c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
              |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
              |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let H := Real.log (1 / j)
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          Cb * entryR L ≤ flowTime L β - Klook * H ∧
          c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β| + |vRate L β| + |uRate L β| +
            |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ order →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
              ENNReal.ofReal (Cmom k)) ∧
          j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
          ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
            let r := chiReal L γ / χ
            let scale := (1 - r) / (G * r * χ)
            0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_rows : ∃ R : ℝ, 0 < R ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))
      (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) ≤
        ENNReal.ofReal (R * flowG L β * flowV L β ^ 2 * entryJ L ^ (-(247 / 250) : ℝ)))
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) := by
  exact Auxiliary2620.early_mixed_return_of_unmarked_gain
    h_entry_coarse_inputs_for_early_analytic_estimates
    (fun C₀ hC₀ => Auxiliary2620.unmarked_gain_of_rows
      h_entry_coarse_inputs_for_early_analytic_estimates h_rows C₀ hC₀) C₀ hC₀

end Z6

end
