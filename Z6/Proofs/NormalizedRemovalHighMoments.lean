module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.HigherTripleContactPairMoment

/-!
# High pivotal moments of the removal measures

The deficit part uses the pivotal volume moment with empty deletion set. The contact part uses the
moment between two contact ends and the second pair moment.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem interaction_sum_le_one {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (c : Site) :
    (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L ((i : Site) - c))) ≤ 1 := by
  calc
    _ ≤ ∑' i : Site, ENNReal.ofReal (interaction L (i - c)) :=
      CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
    _ = 1 := by
      trans ∑' i : Site, ENNReal.ofReal (interaction L i)
      · exact (Equiv.subRight c).tsum_eq (fun i => ENNReal.ofReal (interaction L i))
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem deficit_weight_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (c : Site) :
    (∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
      ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
        offDeficit L β A 1 1 i j)) ≤ ENNReal.ofReal (chiReal L β ^ 2) := by
  have hkernel (i j : Site) : offDeficit L β A 1 1 i j ≤ chiReal L β ^ 2 := by
    simpa only [volumeMoment_one, chiReal_coe, pow_two] using
      Auxiliary271.offDeficit_le hβ A 1 1 le_rfl le_rfl i j
  calc
    _ ≤ ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
        ENNReal.ofReal (interaction L i) * ENNReal.ofReal (interaction L ((j : Site) - c)) *
          ENNReal.ofReal (chiReal L β ^ 2) := by
      refine tsum_le_tsum fun i => tsum_le_tsum fun j => ?_
      rw [← ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
        ← ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
          (Bridge.interaction_nonneg L _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hkernel i j)
        (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)))
    _ = (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L i)) *
        ((∑' j : {j : Site // j ∉ A}, ENNReal.ofReal (interaction L ((j : Site) - c))) *
          ENNReal.ofReal (chiReal L β ^ 2)) := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      have hzero := interaction_sum_le_one hL A 0
      simp only [sub_zero] at hzero
      calc
        _ ≤ 1 * (1 * ENNReal.ofReal (chiReal L β ^ 2)) :=
          mul_le_mul' hzero (mul_le_mul_left (interaction_sum_le_one hL A c) _)
        _ = _ := by simp

private theorem removal_integral_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Config → Site → ℝ≥0∞) :
    (∫⁻ ω, finLift (fun A : Finset Site =>
      ∑ c ∈ A, F ω c *
        ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
          ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
            offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (chiReal L β ^ 2) *
        (∫⁻ ω, ∑' c : cluster ω 0, F ω c ∂percolationMeasure L β) := by
  classical
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hω (by rw [h]; rfl)
  have hsum : (∑' c : (hfin.toFinset : Set Site), F ω c) = ∑ c ∈ hfin.toFinset, F ω c :=
    Finset.tsum_subtype hfin.toFinset (F ω)
  rw [← hfin.coe_toFinset, finLift_coe, hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ =>
    (mul_le_mul_right (deficit_weight_le hL hβ hfin.toFinset c) (F ω c)).trans_eq
      (mul_comm _ _)

private theorem volume_rpow_le {z : ℝ≥0∞} {C p : ℝ}
    (hz : z ≤ ENNReal.ofReal C) (hC : 0 ≤ C) (hp : 0 ≤ p) :
    (1 + z) ^ p ≤ ENNReal.ofReal ((1 + C) ^ p) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]
  exact ENNReal.rpow_le_rpow (add_le_add_right hz 1) hp

set_option linter.unusedVariables false in
theorem normalized_removal_high_moments_of_inputs
    (h_pivotal_volume_moment_bound :
      ∀ (j : ℕ) (hj : 1 ≤ j),
        ∃ C : ℝ,
          ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
          ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let z := volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
            ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
              (1 + z) ^ (1 / 2 : ℝ))
    (h_marked_contact_pivotal_moment :
      ∀ (r : ℕ) (hr : 1 ≤ r)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
            let ν (j : ℕ)
                (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
                (C.card : ℝ≥0∞) * ∫⁻ ω,
                  ∑' A : clustersOff C ω,
                    ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                        ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                  ∂percolationMeasure L β) C) /
                ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := G * χ / a
            ∀ (j : ℕ), 1 ≤ j → ∀ i : Fin (j + 1),
              ν j (fun ω _ u w =>
                  ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
                ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
                  (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                  (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ))
    (h_two_contact_ends_pivotal_bounds :
      ∀ (r : ℕ) (hr : 1 ≤ r)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
            let ν (j : ℕ)
                (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
                (C.card : ℝ≥0∞) * ∫⁻ ω,
                  ∑' A : clustersOff C ω,
                    ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                        ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                  ∂percolationMeasure L β) C) /
                ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := G * χ / a
            let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
              ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
                ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
                  p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                  m ≤ ({e ∈ pivotalBonds ω u v |
                    p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                      p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                  ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                    ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                      ℝ≥0∞) ≤ ENNReal.ofReal R
            let m' (m : ℕ) := (m + 1) / 2 - 1
            (∀ (ω : Bond → Bool) (u₁ u₂ w : Fin 6 → ℤ),
              u₂ ∈ cluster ω u₁ → w ∈ cluster ω u₁ →
              pivotalDist ω u₁ u₂ ≤ pivotalDist ω u₁ w + pivotalDist ω u₂ w ∧
                ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → E ω u₁ u₂ m R →
                  E ω u₁ w (m' m) R ∨ E ω u₂ w (m' m) R) ∧
              ∀ (j : ℕ), 1 ≤ j → ∀ i₁ i₂ : Fin (j + 1),
                (ν j (fun ω _ u _ =>
                    ENNReal.ofReal (((pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r)) ≤
                  ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
                    (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                    (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)) ∧
                ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
                  ν j (fun ω _ u _ =>
                      if E ω (u i₁) (u i₂) m R then
                        ENNReal.ofReal ((1 + (pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r) else 0) ≤
                    ENNReal.ofReal (C₂ * G⁻¹ * (1 + flowB L β) ^ r *
                      (nχ / (m' m : ℝ)) ^ (1 / 2 : ℝ) *
                      Real.exp (-((β : ℝ) * a * (m' m : ℝ) / (32 * Real.sqrt R)))) *
                      (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                      (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ))
    (h_stopped_normalized_volume_moments :
      ∀ (n : ℕ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_pair_normalized_contact_moment :
      ∀ (j : ℕ) (hj : 1 ≤ j)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
            pair (fun A C => Y A C ^ j) ≤
              ENNReal.ofReal (C₁ * flowB L β ^ j) *
                (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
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
    (q : ℝ) (hq : 0 ≤ q) (J : ℕ) (hJ : q < (J : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let H (q : ℝ) :=
          (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
            ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
              ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                  offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
        let C (q : ℝ) :=
          ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
        H J ≤ ENNReal.ofReal (C₁ * (G ^ 2)⁻¹ * flowB L β ^ J) ∧
          C J ≤ ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ (J + 1)) := by
  have hJ₁ : 1 ≤ J := by
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro he
      subst J
      simp only [Nat.cast_zero] at hJ
      exact (not_lt_of_ge hq) hJ)
  obtain ⟨Ch, hCh⟩ := h_pivotal_volume_moment_bound J hJ₁
  obtain ⟨Ce, _, Le, hLe⟩ :=
    h_two_contact_ends_pivotal_bounds J hJ₁ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cv, hCv, Lv, hLv⟩ :=
    h_stopped_normalized_volume_moments (max 5 (2 * J + 2)) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cp, Lp, hLp⟩ := h_pair_normalized_contact_moment 2 (by decide) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hLw⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  clear h_pivotal_volume_moment_bound h_marked_contact_pivotal_moment
    h_two_contact_ends_pivotal_bounds h_stopped_normalized_volume_moments
    h_pair_normalized_contact_moment h_stopped_scale_window
  let volumeFactor : ℝ := (1 + Cv) ^ (1 / 2 : ℝ)
  let pairConst : ℝ := |Cp| * (1 + 1 : ℝ) ^ (1 / 2 : ℝ) * volumeFactor
  let deficitConst : ℝ := 2 ^ J * |Ch| * volumeFactor
  let contactConst : ℝ := |Ce| * Real.sqrt pairConst * (1 + Cv) ^ (1 / 4 : ℝ)
  refine ⟨max deficitConst contactConst, max (max Le Lv) (max (max Lp Lw) (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T hhist β hβ hs hT
  dsimp only []
  have he : Le ≤ L := by omega
  have hv : Lv ≤ L := by omega
  have hp : Lp ≤ L := by omega
  have hw : Lw ≤ L := by omega
  have hL₁ : 1 ≤ L := by omega
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := by omega
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa only [ENNReal.ofReal_coe_nnreal]
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL₁
    linarith
  have hβhalf := ((hLw L hw T hhist).2.2 β hβ hs' hT).1
  clear hLw
  have hβpos : 0 < (β : ℝ) := by linarith
  have hG := Auxiliary243.flowG_pos hL₁ hβ
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hV : 0 ≤ volumeFactor := by dsimp [volumeFactor]; positivity
  have hP : 0 ≤ pairConst := by dsimp [pairConst]; positivity
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hvol (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ max 5 (2 * J + 2)) :
      volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
        ENNReal.ofReal (zetaReal L β)) ^ (k - 1)) ≤ ENNReal.ofReal Cv := by
    obtain ⟨_, hbound, hid⟩ := hLv L hv T hhist β hβ hs hT k hk hk'
    rw [Auxiliary253.volumeBiased_Z_eq hβ, hid]
    exact ENNReal.ofReal_le_ofReal hbound
  have hvH := hvol (J + 2) (by omega) (by omega)
  rw [show J + 2 - 1 = J + 1 by omega] at hvH
  have hvC := hvol (2 * J + 2) (by omega) (le_max_right _ _)
  have hvP := hvol 5 (by omega) (le_max_left _ _)
  have hlam := (Auxiliary242.lambda_le_one hL₁ hLc hhist hβ hs hT).2
  have hη : eta1 L β ≤ 1 := by
    have ht := (hhist.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' hs' hT).2.2.2.1
    exact (le_trans (le_add_right (le_add_right le_rfl))
      (by simpa only [Real.toNNReal_coe] using ht)).trans (ENNReal.ofReal_le_one.mpr hlam)
  let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  have ha : 0 < a := by
    apply div_pos (entryJ_pos hL₁)
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos hβpos (entryJ_pos hL₁))
  let D := 2 / (flowG L β * chiReal L β)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hclock (d : ℕ) :
      ENNReal.ofReal ((d : ℝ) / (flowG L β * chiReal L β / a)) ^ J ≤
        ENNReal.ofReal (D ^ J) * ENNReal.ofReal (((β : ℝ) * a * d) ^ J) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hD _), ← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    rw [div_div_eq_mul_div]
    dsimp [D]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (mul_pos hG hχ)]
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) * a by positivity)
      (show 0 ≤ 2 * (β : ℝ) - 1 by linarith)]
  have hsum :
      (∫⁻ ω, ∑' c : cluster ω 0,
        ENNReal.ofReal (((pivotalDist ω 0 c : ℝ) /
          (flowG L β * chiReal L β / a))) ^ J ∂percolationMeasure L β) ≤
        ENNReal.ofReal (D ^ J) *
          (∫⁻ ω, ∑' c : cluster ω 0, ENNReal.ofReal
            (((β : ℝ) * a * pivotalDist ω 0 c) ^ J) ∂percolationMeasure L β) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun c => hclock (pivotalDist ω 0 c)
  have hraw := hCh L hL₁ β (by exact_mod_cast hβpos) ∅ 0 hβ
  have hraw_eq :
      (∫⁻ ω, ∑' c : clusterOff ∅ ω (0 : Site), ENNReal.ofReal
          (((β : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 c) ^ J) ∂percolationMeasure L β) =
      (∫⁻ ω, ∑' c : cluster ω 0, ENNReal.ofReal
          (((β : ℝ) * a * pivotalDist ω 0 c) ^ J) ∂percolationMeasure L β) := by
    refine lintegral_congr fun ω => ?_
    rw [Auxiliary271.closeAt_empty]
    have heq : clusterOff ∅ ω (0 : Site) = cluster ω 0 :=
      (clusterOff_of_notMem (Finset.notMem_empty _) ω).trans (by rw [Auxiliary271.closeAt_empty])
    exact congrArg (fun S : Set Site =>
      ∑' c : S, ENNReal.ofReal (((β : ℝ) * a * pivotalDist ω 0 c) ^ J)) heq
  change (∫⁻ ω, ∑' c : clusterOff ∅ ω (0 : Site), ENNReal.ofReal
      (((β : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 c) ^ J) ∂percolationMeasure L β) ≤ _ at hraw
  rw [hraw_eq] at hraw
  have hraw' :
      (∫⁻ ω, ∑' c : cluster ω 0, ENNReal.ofReal
          (((β : ℝ) * a * pivotalDist ω 0 c) ^ J) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (|Ch| * zetaReal L β ^ ((J : ℝ) / 2)) *
          ENNReal.ofReal (chiReal L β) * ENNReal.ofReal volumeFactor := by
    refine hraw.trans (mul_le_mul' (mul_le_mul' ?_ hχe.le) ?_)
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hζ.le _))
    · exact volume_rpow_le hvH hCv.le (by norm_num)
  constructor
  · simp only [ENNReal.rpow_natCast]
    refine (ENNReal.div_le_div_right (removal_integral_le hL₁ hβ _) _).trans ?_
    have hscaled := hsum.trans (mul_le_mul' le_rfl hraw')
    refine (ENNReal.div_le_div_right (mul_le_mul' le_rfl hscaled) _).trans ?_
    rw [← ENNReal.ofReal_mul' hχ.le, ← ENNReal.ofReal_mul' hV,
      ← ENNReal.ofReal_mul (pow_nonneg hD _), ← ENNReal.ofReal_mul (sq_nonneg (chiReal L β)),
      ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hG _) (pow_pos hχ _))]
    apply ENNReal.ofReal_le_ofReal
    have hBeq : flowB L β = Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) := by
      rw [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_div, mul_comm (chiReal L β)]
    have hpow : zetaReal L β ^ ((J : ℝ) / 2) = (Real.sqrt (zetaReal L β)) ^ J := by
      rw [show (J : ℝ) / 2 = (1 / 2 : ℝ) * (J : ℝ) by ring,
        Real.rpow_mul hζ.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left deficitConst contactConst) (inv_nonneg.mpr (sq_nonneg _)))
      (pow_nonneg hB _))
    apply le_of_eq
    rw [hpow, hBeq]
    dsimp [D, deficitConst]
    simp only [div_pow, mul_pow]
    field_simp
  · have hpair := hLp L hp T hhist β hβ hs hT
    have hηpow : (1 + eta1 L β) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((1 + 1 : ℝ) ^ (1 / 2 : ℝ)) := by
      apply volume_rpow_le (C := 1) _ zero_le_one (by norm_num)
      simpa only [ENNReal.ofReal_one] using hη
    have hpair' := hpair.trans
      (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cp)
          (sq_nonneg (flowB L β)))) hηpow) (volume_rpow_le hvP hCv.le (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    have hcombine :
        ENNReal.ofReal (|Cp| * flowB L β ^ 2) *
          ENNReal.ofReal ((1 + 1 : ℝ) ^ (1 / 2 : ℝ)) * ENNReal.ofReal volumeFactor =
        ENNReal.ofReal (pairConst * flowB L β ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ |Cp| * flowB L β ^ 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ |Cp| * flowB L β ^ 2 * (1 + 1 : ℝ) ^ (1 / 2 : ℝ))]
      congr 1
      dsimp [pairConst]
      ring
    change _ ≤ ENNReal.ofReal (|Cp| * flowB L β ^ 2) *
      ENNReal.ofReal ((1 + 1 : ℝ) ^ (1 / 2 : ℝ)) * ENNReal.ofReal volumeFactor at hpair'
    rw [hcombine] at hpair'
    have hpair'' := ENNReal.rpow_le_rpow hpair' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hP (sq_nonneg _)) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hP, Real.sqrt_sq hB] at hpair''
    have hends := ((hLe L he T hhist β hβ hs hT).2 1 le_rfl 0 1).1
    have hclock_nonneg (d : ℕ) : 0 ≤ (d : ℝ) / (flowG L β * chiReal L β / a) :=
      div_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hG.le hχ.le) ha.le)
    have hterm (d : ℕ) :
        ENNReal.ofReal ((d : ℝ) / (flowG L β * chiReal L β / a)) ^ J =
        ENNReal.ofReal (((d : ℝ) / (flowG L β * chiReal L β / a)) ^ J) :=
      (ENNReal.ofReal_pow (hclock_nonneg d) J).symm
    dsimp only [a] at hterm
    simp only [ENNReal.rpow_natCast, hterm]
    have hcoeff :
        ENNReal.ofReal (Ce * flowG L β ^ (-(1 / 2) : ℝ) * flowB L β ^ J) ≤
          ENNReal.ofReal (|Ce| * flowG L β ^ (-(1 / 2) : ℝ) * flowB L β ^ J) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hG.le _)) (pow_nonneg hB _))
    have hquarter := volume_rpow_le hvC hCv.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine hends.trans ((mul_le_mul' (mul_le_mul' hcoeff hpair'') hquarter).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ |Ce| * flowG L β ^ (-(1 / 2) : ℝ) * flowB L β ^ J),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ |Ce| * flowG L β ^ (-(1 / 2) : ℝ) * flowB L β ^ J *
        (Real.sqrt pairConst * flowB L β))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = contactConst * flowG L β ^ (-(1 / 2) : ℝ) * flowB L β ^ (J + 1) := by
        dsimp [contactConst]
        rw [pow_succ (flowB L β)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hG.le _)) (pow_nonneg hB _)

end Z6

end
