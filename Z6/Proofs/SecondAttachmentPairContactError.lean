module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.TripleContactPairMoments

/-!
# Second attachment pair contact error

The row estimate controls the centered error by Cauchy–Schwarz. The deletion comparison splits the
other error into the capped first deletion and an exterior tail.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev ContactSite := Fin 6 → ℤ

open Auxiliary60 (pairEval)

private theorem contact_pair_add {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : Set ContactSite → Set ContactSite → ℝ≥0∞) :
    pairEval L β (fun A C => F A C + H A C) = pairEval L β F + pairEval L β H := by
  unfold pairEval
  simp only [mul_add]
  rw [← ENNReal.add_div]
  congr 1
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C)
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * H A C)

private theorem contact_pair_const_mul {L : ℕ} {β : ℝ≥0} (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (F : Set ContactSite → Set ContactSite → ℝ≥0∞) :
    pairEval L β (fun A C => a * F A C) = a * pairEval L β F := by
  unfold pairEval rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' a _ ha]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun _ => by ring

private theorem contact_pair_mono {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set ContactSite → Set ContactSite → ℝ≥0∞}
    (h : ∀ A C : Finset ContactSite, A.Nonempty → Disjoint A C → F A C ≤ H A C) :
    pairEval L β F ≤ pairEval L β H := by
  apply ENNReal.div_le_div_right _ _
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  apply ENNReal.div_le_div_right _ _
  refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
  obtain ⟨x, hx⟩ := B.property.1
  let A := (hω 0).toFinset
  let C := (hω x).toFinset
  have hA : cluster ω 0 = (A : Set ContactSite) := (hω 0).coe_toFinset.symm
  have hC : (C : Set ContactSite) = B.1 := (hω x).coe_toFinset.trans hx
  have hne : A.Nonempty := ⟨0, Finset.mem_coe.mp (hA ▸ mem_cluster_self ω 0)⟩
  have hxA : x ∉ A := by
    intro hxA
    have hmem : x ∈ cluster ω 0 := hA.symm ▸ Finset.mem_coe.mpr hxA
    exact B.property.2 (hx.symm.trans (cluster_eq_of_mem hmem))
  have hdisj : Disjoint A C :=
    Finset.disjoint_left.mpr fun z hzA hzC =>
      Auxiliary45.cluster_disjoint_of_root_cluster_eq ω A hA hxA
        ((hω x).coe_toFinset ▸ show z ∈ (C : Set ContactSite) from hzC) hzA
  have hbound := h A C hne hdisj
  rwa [← hA, hC] at hbound

private theorem contact_exterior_aemeasurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset ContactSite)
    (H : Set ContactSite → ℝ≥0∞) :
    AEMeasurable (fun ω => ∑' C : clustersOff A ω, H C.1) (percolationMeasure L β) := by
  have hm := Auxiliary45.measurable_tsum_clustersOff A
    (fun C => if C.Finite then H C else 0) (fun C hC => ite_eq_right hC)
  refine hm.aemeasurable.congr ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  refine tsum_congr fun C => ite_eq_left ?_
  obtain ⟨x, _, hx⟩ := C.property
  rw [hx]
  exact (hω x).subset (cluster_mono (Auxiliary13.closeAt_le A ω) x)

private theorem contact_pair_root_factor {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Y : Set ContactSite → Set ContactSite → ℝ≥0∞)
    (g : Set ContactSite → ℝ≥0∞)
    (hpair : ∀ F, volumeBiased L β (attachmentRow L β F) = pairEval L β F) :
    pairEval L β (fun A C => Y A C * g A) =
      volumeBiased L β (fun A => attachmentRow L β Y A * g A) := by
  rw [← hpair]
  refine Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_
  rw [← hA.coe_toFinset]
  let B := hA.toFinset
  change attachmentRow L β (fun A C => Y A C * g A) B =
    attachmentRow L β Y B * g B
  rw [attachmentRow_coe, attachmentRow_coe]
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  rw [lintegral_mul_const'' (g B) (contact_exterior_aemeasurable hβ B
      (fun C => (C.encard : ℝ≥0∞) * mergeRate L B C * Y B C)),
    div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

private theorem contact_volume_cs {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (q g : Set ContactSite → ℝ≥0∞) :
    volumeBiased L β (fun A => q A * g A) ≤
      volumeBiased L β (fun A => q A ^ 2) ^ (1 / 2 : ℝ) *
        volumeBiased L β (fun A => g A ^ 2) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (rootedLaw L β) Real.HolderConjugate.two_two
    (Auxiliary257.aemeasurable_rootedLaw L β (fun p => q p.1))
    (Auxiliary257.aemeasurable_rootedLaw L β (fun p => g p.1))
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => q A * g A),
    Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => q A ^ 2),
    Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => g A ^ 2)] at h
  exact h

private theorem contact_cs_power {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d cq cg : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hcq : 0 ≤ cq) (hcg : 0 ≤ cg)
    (q g : Set ContactSite → ℝ≥0∞)
    (hq : volumeBiased L β (fun A => q A ^ 2) ≤ ENNReal.ofReal (cq * d ^ (1 + 1 / 2000 : ℝ)))
    (hg : volumeBiased L β (fun A => g A ^ 2) ≤ ENNReal.ofReal (cg * d)) :
    volumeBiased L β (fun A => q A * g A) ≤
      ENNReal.ofReal ((cq * cg) ^ (1 / 2 : ℝ) * d ^ (1 + 3 * (1 / 2000) / 8 : ℝ)) := by
  refine (contact_volume_cs hβ q g).trans ?_
  calc
    _ ≤ ENNReal.ofReal (cq * d ^ (1 + 1 / 2000 : ℝ)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (cg * d) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((cq * cg) ^ (1 / 2 : ℝ) * d ^ (1 + (1 / 2000) / 2 : ℝ)) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [show cq * d ^ (1 + 1 / 2000 : ℝ) * (cg * d) =
          (cq * cg) * (d ^ (1 + 1 / 2000 : ℝ) * d) by ring,
        Real.mul_rpow (by positivity : 0 ≤ cq * cg) (by positivity),
        ← Real.rpow_add_one hd.ne', ← Real.rpow_mul hd.le]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)

set_option linter.unusedVariables false in
theorem second_attachment_pair_contact_error_of_inputs
    (h_conditional_contact_row_second_moment :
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
                let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
                let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                  (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                      mergeRate L A C * f C ∂percolationMeasure L β) /
                    ENNReal.ofReal (G * χ * A.card)
                let κ : ℝ := (1 / 250 : ℝ) / 8
                volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
                  ENNReal.ofReal (C * lam ^ (1 + κ)))
    (h_second_deletion_capped_by_first_deletion :
      ∀ (j : ℕ) (hj : 1 ≤ j)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
          ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
            ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
              ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
                entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
                let Site := Fin 6 → ℤ
                let G := flowG L β
                let χ := chiReal L β
                let ζ := zetaReal L β
                let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
                let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                  (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                      mergeRate L A C * f C ∂percolationMeasure L β) /
                    ENNReal.ofReal (G * χ * A.card)
                let ell (m : ℕ) (A C : Finset Site) :=
                  ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                    (offMoment L β A m x - offMoment L β (A ∪ C) m x)
                let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                  ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
                ∀ h : ℝ, 1 ≤ h →
                  let tail (A : Finset Site) := R A (fun C =>
                    if ENNReal.ofReal h < Z C then Z C else 0)
                  (∀ A C : Finset Site, A.Nonempty → Disjoint A C →
                    loss 2 A C ≤ ENNReal.ofReal (2 * h) * loss 1 A C + tail A) ∧
                  volumeBiased L β (finLift (fun A => tail A ^ 2)) ≤
                    ENNReal.ofReal (C * G⁻¹ * h ^ (-(j : ℝ))))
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
    (h_marked_attachment_means :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
          secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
          volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
          volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              (let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
              (let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
          (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
            |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
            (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
              flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
              flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
            (∀ βs : ℝ≥0, βs ≤ βt →
              flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
              let d := flowLambda L βt
              let ε := Cw * d * Real.log (1 / d)
              let h := flowTime L βt - flowTime L βs
              flowLambda L βs ≤ 2 * d ∧
              |flowG L βs / flowG L βt - 1| ≤ ε ∧
              |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
              |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
            (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
              flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
            c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
            (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
            (let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
            let E := rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                  (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
            lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
            p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
            (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := flowG L β * chiReal L β / aβ
            nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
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
            ENNReal.ofReal (C * lam ^ (1 + 3 * κ / 8)) := by
  obtain ⟨Cq, hCq, Lq, hq⟩ := h_conditional_contact_row_second_moment δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Cd, hCd, Ld, hdeletion⟩ :=
    h_second_deletion_capped_by_first_deletion 64000 (by norm_num) δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨C₁, hC₁, L₁, hfirst⟩ := h_first_attachment_pair_contact_error δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨c, hc, Ct, -, Cw, -, Ca, -, Lw, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_, -, hrows⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hrow⟩ := hrows δ M c₀ K K' hδ hc₀ hc₀₁
  let L₀ := max (max (max Lq Ld) (max L₁ Lw)) (max Lr (max 1 ⌈c₀⁻¹⌉₊))
  refine ⟨(Cq * 1) ^ (1 / 2 : ℝ) + 2 * C₁ + (Cq * (Cd * c⁻¹)) ^ (1 / 2 : ℝ),
    by positivity, L₀, ?_⟩
  intro L hL T H β hβ hs ht Site G χ lam E Y D ell loss κ
  have hbounds := hL
  simp only [L₀, max_le_iff] at hbounds
  obtain ⟨⟨⟨hLq, hLd⟩, hL₁, hLw⟩, hLr, hLpos, hLc⟩ := hbounds
  obtain ⟨hlam, hlam₁⟩ : 0 < lam ∧ lam ≤ 1 := Auxiliary242.lambda_le_one hLpos hLc H hβ hs ht
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have hnonneg : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  have hG : c * lam ^ (0.287 : ℝ) ≤ G :=
    ((hwindow L hLw T H).2.2 β hβ hs' ht).2.2.2.1
  have hη := Auxiliary2967.eta2_le_lambda H hβ hs' ht
  have hmean := (h_marked_attachment_means L hLpos β hβ).2.1
  have hpair : ∀ F, volumeBiased L β (attachmentRow L β F) = pairEval L β F :=
    (hrow L hLr T H β hβ hs ht).2.1
  let q := attachmentRow L β Y
  let err (A : Set Site) := ENNReal.ofReal |D 2 A - 1 - vRate L β / 3|
  let h := lam ^ (-κ / 8)
  have hh : 1 ≤ h := by
    dsimp [h]
    nth_rw 1 [← Real.rpow_zero lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num [κ])
  let tail (A : Set Site) := attachmentRow L β (fun _ C =>
    if ENNReal.ofReal h < (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
      (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0) A
  have hκ : κ = 1 / 2000 := by norm_num [κ]
  have hq₂ : volumeBiased L β (fun A => q A ^ 2) ≤
      ENNReal.ofReal (Cq * lam ^ (1 + κ)) := by
    refine le_trans (le_of_eq (Auxiliary257.volumeBiased_congr hβ ?_)) (hq L hLq T H β hβ hs ht)
    intro A hA _
    rw [← hA.coe_toFinset, finLift_coe]
    exact congrArg (fun x : ℝ≥0∞ => x ^ 2) (attachmentRow_coe L β Y hA.toFinset)
  have herr₂ : volumeBiased L β (fun A => err A ^ 2) ≤ ENNReal.ofReal (1 * lam) := by
    rw [one_mul]
    refine le_trans (le_of_eq (Auxiliary257.volumeBiased_congr hβ ?_)) hη
    intro A hA _
    rw [← hA.coe_toFinset]
    simp only [err, D, finLift_coe, centredD2, hmean, sub_add_eq_sub_sub]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  obtain ⟨hloss, htail₂⟩ := hdeletion L hLd T H β hβ hs ht h hh
  have htail₂' : volumeBiased L β (fun A => tail A ^ 2) ≤
      ENNReal.ofReal (Cd * G⁻¹ * h ^ (-(64000 : ℝ))) := by
    change _ ≤ ENNReal.ofReal (Cd * G⁻¹ * h ^ (-(64000 : ℝ))) at htail₂
    refine (le_of_eq (Auxiliary257.volumeBiased_congr hβ ?_)).trans htail₂
    intro A hA _
    rw [← hA.coe_toFinset, finLift_coe]
    exact congrArg (fun x : ℝ≥0∞ => x ^ 2) (attachmentRow_coe L β _ hA.toFinset)
  have htailBound : volumeBiased L β (fun A => tail A ^ 2) ≤
      ENNReal.ofReal ((Cd * c⁻¹) * lam) := by
    refine htail₂'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : h ^ (-(64000 : ℝ)) = lam ^ (4 : ℝ) := by
      dsimp [h]
      rw [← Real.rpow_mul hlam.le]
      congr 1
      norm_num [κ]
    rw [hpow]
    calc
      Cd * G⁻¹ * lam ^ (4 : ℝ) ≤ Cd * (c * lam ^ (0.287 : ℝ))⁻¹ * lam ^ (4 : ℝ) := by
        gcongr
      _ = (Cd * c⁻¹) * lam ^ (4 - 0.287 : ℝ) := by
        rw [mul_inv_rev, Real.rpow_sub hlam _ _]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (show (1 : ℝ) ≤ 4 - 0.287 by norm_num)
  have hcenter : E (fun A C => Y A C * err A) ≤
      ENNReal.ofReal ((Cq * 1) ^ (1 / 2 : ℝ) * lam ^ (1 + 3 * κ / 8)) := by
    rw [show E = pairEval L β from rfl, contact_pair_root_factor hβ Y err hpair]
    simpa only [← hκ] using contact_cs_power hβ hlam hlam₁ hCq.le zero_le_one q err
      (by simpa only [hκ] using hq₂) herr₂
  have htail : E (fun A C => Y A C * tail A) ≤
      ENNReal.ofReal ((Cq * (Cd * c⁻¹)) ^ (1 / 2 : ℝ) * lam ^ (1 + 3 * κ / 8)) := by
    rw [show E = pairEval L β from rfl, contact_pair_root_factor hβ Y tail hpair]
    simpa only [← hκ] using contact_cs_power hβ hlam hlam₁ hCq.le (by positivity) q tail
      (by simpa only [hκ] using hq₂) htailBound
  have h₁ : E (fun A C => Y A C * loss 1 A C) ≤ ENNReal.ofReal (C₁ * lam ^ (1 + κ / 2)) := by
    refine le_trans ?_ (hfirst L hL₁ T H β hβ hs ht)
    exact contact_pair_mono hβ
      (F := fun A C => Y A C * loss 1 A C)
      (H := fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C))
      (fun A C _ _ => mul_le_mul_right (le_add_left le_rfl) (Y A C))
  have hcap : ENNReal.ofReal (2 * h) * E (fun A C => Y A C * loss 1 A C) ≤
      ENNReal.ofReal ((2 * C₁) * lam ^ (1 + 3 * κ / 8)) := by
    refine (mul_le_mul_right h₁ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [h]
    calc
      2 * lam ^ (-κ / 8) * (C₁ * lam ^ (1 + κ / 2)) =
          (2 * C₁) * (lam ^ (-κ / 8) * lam ^ (1 + κ / 2)) := by ring
      _ = (2 * C₁) * lam ^ (1 + 3 * κ / 8) := by
        rw [← Real.rpow_add hlam, show -κ / 8 + (1 + κ / 2) = 1 + 3 * κ / 8 by ring]
      _ ≤ _ := le_rfl
  let a := ENNReal.ofReal (2 * h)
  have hsplit : E (fun A C => Y A C * (err A + loss 2 A C)) ≤
      (E (fun A C => Y A C * err A) +
        a * E (fun A C => Y A C * loss 1 A C)) + E (fun A C => Y A C * tail A) := by
    rw [show E = pairEval L β from rfl, ← contact_pair_const_mul a ENNReal.ofReal_ne_top,
      ← contact_pair_add hβ, ← contact_pair_add hβ]
    refine contact_pair_mono hβ fun A C hA hAC => ?_
    have hAC' : loss 2 A C ≤ a * loss 1 A C + tail A := by
      dsimp only [tail]
      rw [attachmentRow_coe]
      exact hloss A C hA hAC
    calc
      _ ≤ Y A C * (err A + (a * loss 1 A C + tail A)) :=
        mul_le_mul_right (add_le_add_right hAC' (err A)) (Y A C)
      _ = _ := by ring
  refine hsplit.trans ((add_le_add (add_le_add hcenter hcap) htail).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← add_mul, ← add_mul]

end Z6

end
